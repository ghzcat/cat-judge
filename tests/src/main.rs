//! Runs build/cat_judge.so (written in Lean) in LiteSVM, the real Solana VM, on the real IBM shots,
//! on random runs against a plain Rust version of the rule, and against misuse.
use {
    litesvm::LiteSVM, sha2::{Digest, Sha256}, solana_account::Account, solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction}, solana_keypair::Keypair, solana_message::Message,
    solana_signer::Signer, solana_transaction::Transaction,
};
const HEADER: usize = 128;

struct Rig { svm: LiteSVM, loader: Keypair, program: Address, cu: u64, load_cu: u64, why: String }
impl Rig {
    fn new() -> Self {
        let mut svm = LiteSVM::new();
        let (loader, program) = (Keypair::new(), Address::new_unique());
        svm.airdrop(&loader.pubkey(), 100_000_000_000).unwrap();
        svm.add_program(program, &std::fs::read(std::env::var("CAT_JUDGE_SO").unwrap_or(concat!(env!("CARGO_MANIFEST_DIR"), "/../build/cat_judge.so").into())).unwrap()).unwrap();
        Rig { svm, loader, program, cu: 0, load_cu: 0, why: String::new() }
    }
    fn new_box(&mut self, size: usize, owner: Address) -> Address {
        let a = Address::new_unique();
        self.svm.set_account(a, Account { lamports: 1_000_000_000, data: vec![0; size], owner, ..Default::default() }).unwrap();
        a
    }
    fn send(&mut self, b: Address, data: Vec<u8>, by: &Keypair, signs: bool, writable: bool) -> bool {
        self.svm.expire_blockhash();
        let meta = if writable { AccountMeta::new(b, false) } else { AccountMeta::new_readonly(b, false) };
        let ix = Instruction { program_id: self.program, accounts: vec![meta, AccountMeta::new_readonly(by.pubkey(), signs)], data };
        // SetComputeUnitLimit: a judge reads every shot four times over, more than the default 200,000 CU allow.
        let limit = Instruction { program_id: "ComputeBudget111111111111111111111111111111".parse().unwrap(), accounts: vec![], data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat() };
        let payer = self.loader.insecure_clone();
        let mut signers = vec![&payer];
        if signs && by.pubkey() != payer.pubkey() { signers.push(by); }
        let tx = Transaction::new(&signers, Message::new(&[limit, ix], Some(&payer.pubkey())), self.svm.latest_blockhash());
        match self.svm.send_transaction(tx) { Ok(m) => { self.cu = m.compute_units_consumed; true } Err(e) => { self.why = format!("{:?}", e.err); false } }
    }
    fn ok(&mut self, b: Address, data: Vec<u8>) -> bool { let l = self.loader.insecure_clone(); self.send(b, data, &l, true, true) }
    fn data(&self, b: Address) -> Vec<u8> { self.svm.get_account(&b).unwrap().data }
    /// Open, load in 900-byte pieces, judge. Returns (alive, dead, even, verdict, passed).
    fn run(&mut self, z: &[u16], x: &[u16]) -> [u64; 5] {
        let bytes: Vec<u8> = z.iter().chain(x).flat_map(|v| v.to_le_bytes()).collect();
        let b = self.new_box(HEADER + bytes.len(), self.program);
        self.load_cu = 0;
        assert!(self.ok(b, vec![0]), "open");
        for (i, c) in bytes.chunks(900).enumerate() { assert!(self.ok(b, load((i * 900) as u64, c)), "load {i}"); self.load_cu = self.load_cu.max(self.cu); }
        assert!(self.ok(b, vec![2]), "judge: {}", self.why);
        let d = self.data(b);
        assert_eq!(d[0], 2);
        assert_eq!(d[80..112], Sha256::digest(&bytes)[..], "hash");
        assert_eq!(d[HEADER..], bytes[..], "shots unchanged");
        let w = |o: usize| u64::from_le_bytes(d[o..o + 8].try_into().unwrap());
        [w(40), w(48), w(56), w(64), w(72)]
    }
}
fn load(offset: u64, bytes: &[u8]) -> Vec<u8> { let mut d = vec![1]; d.extend(offset.to_le_bytes()); d.extend(bytes); d }

/// The rule again, in plain Rust with fractions, written without looking at the Lean program's loops.
fn expected(z: &[u16], x: &[u16]) -> [u64; 5] {
    let n = z.len() as f64;
    let kept: Vec<bool> = z.iter().filter(|v| **v == 0 || **v == 4095).map(|v| *v == 4095).collect();
    let verdict = kept.chunks_exact(2).find(|p| p[0] != p[1]).map_or(0, |p| if p[0] { 2 } else { 1 });
    let alive = z.iter().filter(|v| **v == 0).count() as u64;
    let dead = z.iter().filter(|v| **v == 4095).count() as u64;
    let even = x.iter().filter(|v| v.count_ones() % 2 == 0).count() as u64;
    let (p, xx) = ((alive + dead) as f64 / n, (2.0 * even as f64 - n) / n);
    let sigma = (p * (1.0 - p) / n + (1.0 - xx * xx) / (4.0 * n)).sqrt();
    [alive, dead, even, verdict, (p + (xx - 1.0) / 2.0 - 3.0 * sigma > 0.5 + 1e-12) as u64]
}
fn ibm(run: &str) -> Vec<u16> {
    let f = std::fs::read(format!("{}/../shots/ghz12-{run}-result.json", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let j: serde_json::Value = serde_json::from_slice(&f).unwrap();
    let h = j["shotsHex"].as_str().unwrap();
    (0..h.len()).step_by(3).map(|i| u16::from_str_radix(&h[i..i + 3], 16).unwrap()).collect()
}

fn main() {
    let mut r = Rig::new();
    let (z, x) = (ibm("z"), ibm("x"));
    let life1 = r.run(&z, &x);
    println!("life 1 on Solana: alive {} dead {} even {} verdict {} passed {} | judge {} CU, biggest load {} CU", life1[0], life1[1], life1[2], life1[3], life1[4], r.cu, r.load_cu);
    assert_eq!(life1, [1679, 1424, 3310, 2, 1]);
    assert_eq!(life1, expected(&z, &x));

    // Random runs of different sizes and quality, including runs with no verdict and near the line.
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut rnd = |m: u64| { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed % m };
    let (mut seen, mut passed) = ([0; 3], 0);
    for t in 0..400 {
        let n = [1, 2, 3, 7, 40, 300, 1000][t % 7];
        let (good, tilt, coherent) = (rnd(101), rnd(101), 40 + rnd(61));
        let z: Vec<u16> = (0..n).map(|_| if rnd(100) < good { if rnd(100) < tilt { 0 } else { 4095 } } else { rnd(4096) as u16 }).collect();
        let x: Vec<u16> = (0..n).map(|_| { let v = rnd(4096) as u16; if v.count_ones() % 2 == 1 && rnd(100) < coherent { v ^ 1 } else { v } }).collect();
        let got = r.run(&z, &x);
        assert_eq!(got, expected(&z, &x), "random run {t}, n {n}");
        seen[got[3] as usize] += 1; passed += got[4];
    }
    println!("400 random runs match (none {}, alive {}, dead {}; {passed} passed the test)", seen[0], seen[1], seen[2]);
    assert!(seen.iter().all(|c| *c > 5) && passed > 5);
    r.run(&vec![0; 5000], &vec![0; 5000]);
    println!("largest box, 5,000 shots a run: judge {} CU", r.cu);

    // Misuse: each must fail and change nothing.
    let stranger = Keypair::new();
    let me = r.loader.insecure_clone();
    let b = r.new_box(HEADER + 400, r.program);
    let mut no = |r: &mut Rig, what: &str, b: Address, d: Vec<u8>, by: &Keypair, signs: bool, writable: bool| {
        let before = r.data(b);
        assert!(!r.send(b, d, by, signs, writable), "{what}: accepted");
        assert_eq!(before, r.data(b), "{what}: changed the box");
    };
    no(&mut r, "judge before open", b, vec![2], &me, true, true);
    no(&mut r, "load before open", b, load(0, &[1; 8]), &me, true, true);
    no(&mut r, "open without the signature", b, vec![0], &stranger, false, true);
    no(&mut r, "open read-only", b, vec![0], &me, true, false);
    assert!(r.ok(b, vec![0]));
    no(&mut r, "open twice", b, vec![0], &me, true, true);
    no(&mut r, "stranger opens again", b, vec![0], &stranger, true, true);
    no(&mut r, "stranger loads", b, load(0, &[1; 8]), &stranger, true, true);
    no(&mut r, "stranger judges", b, vec![2], &stranger, true, true);
    no(&mut r, "load past the end", b, load(393, &[1; 8]), &me, true, true);
    no(&mut r, "load at a huge offset", b, load(u64::MAX - 3, &[1; 8]), &me, true, true);
    no(&mut r, "load nothing", b, load(0, &[]), &me, true, true);
    no(&mut r, "short load", b, vec![1, 0, 0], &me, true, true);
    no(&mut r, "unknown instruction", b, vec![3], &me, true, true);
    no(&mut r, "empty instruction", b, vec![], &me, true, true);
    assert!(r.ok(b, load(392, &[0; 8])), "load up to the very end");
    assert!(r.ok(b, vec![2]));
    no(&mut r, "load after the verdict", b, load(0, &[1; 8]), &me, true, true);
    no(&mut r, "judge twice", b, vec![2], &me, true, true);
    no(&mut r, "open after the verdict", b, vec![0], &me, true, true);
    let foreign = r.new_box(HEADER + 400, Address::new_unique());
    no(&mut r, "a box of another program", foreign, vec![0], &me, true, true);
    for size in [0, 8, HEADER, HEADER + 402, HEADER + 20_004] {
        let odd = r.new_box(size, r.program);
        no(&mut r, "a box of a wrong size", odd, vec![0], &me, true, true);
    }
    // The box passed as its own loader.
    let twin = Keypair::new();
    let prog = r.program;
    r.svm.set_account(twin.pubkey(), Account { lamports: 1_000_000_000, data: vec![0; HEADER + 400], owner: prog, ..Default::default() }).unwrap();
    no(&mut r, "the box as its own loader", twin.pubkey(), vec![0], &twin, true, true);
    println!("all misuse rejected\nALL OK");
}
