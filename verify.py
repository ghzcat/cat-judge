"""Compare the cat judge on Solana mainnet with the files in this repo. Read-only, no packages needed.
Usage: python3 verify.py [RPC URL]"""
import base64, hashlib, json, pathlib, struct, sys, urllib.request

RPC = sys.argv[1] if len(sys.argv) > 1 else "https://api.mainnet-beta.solana.com"
PROGRAM = "C67VtbJQnJ1ZXShY254wk1hzXQmuZ6m8TZGtwdM8XqP4"
PROGRAM_DATA = "AUzRPnD1GevADEMrj7vmnTh3be5kteUQM39SLAgjJivp"
LIFE_1 = "CMTioxjVuCKUri4QrgD5PS3Y3zi1AijnyX2epoK1w5Ua"
here = pathlib.Path(__file__).parent


def account(address):
    ask = {"jsonrpc": "2.0", "id": 1, "method": "getAccountInfo",
           "params": [address, {"encoding": "base64", "commitment": "finalized"}]}
    request = urllib.request.Request(RPC, json.dumps(ask).encode(),
                                     {"content-type": "application/json", "user-agent": "cat-judge-verify"})
    value = json.load(urllib.request.urlopen(request, timeout=30))["result"]["value"]
    return value["owner"], base64.b64decode(value["data"][0])


def shots(run):
    text = json.loads((here / f"shots/ghz12-{run}-result.json").read_text())["shotsHex"]
    return b"".join(struct.pack("<H", int(text[i:i + 3], 16)) for i in range(0, len(text), 3))


ours, stored = (here / "build/cat_judge.so").read_bytes(), shots("z") + shots("x")
owner, box = account(LIFE_1)
code = account(PROGRAM_DATA)[1][45:]
alive, dead, even, verdict, passed = struct.unpack("<5Q", box[40:80])
print(f"alive {alive}, dead {dead}, even {even}, passed {bool(passed)}, verdict {['none', 'alive', 'dead'][verdict]}")
checks = {
    "program on chain is build/cat_judge.so": code[:len(ours)] == ours and not any(code[len(ours):]),
    "life 1 belongs to the program and is judged": owner == PROGRAM and box[0] == 2,
    "shots on chain are the files in shots/": box[128:] == stored,
    "SHA-256 on chain matches the shots": box[80:112] == hashlib.sha256(stored).digest(),
}
for what, good in checks.items():
    print("OK  " if good else "FAIL", what)
sys.exit(not all(checks.values()))
