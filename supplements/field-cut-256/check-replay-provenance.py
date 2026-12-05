"""Match the replay's inherited source to six immutable Git artifacts. No network requests."""
import hashlib,json,subprocess,sys
from pathlib import Path
p=Path(__file__).resolve().parent;full=(p/'FieldCutReplay.lean').read_bytes();repo=sys.argv[1]
canonical='38b988e97f1dfa13586bce672f9f666bc01495b6';archive='b0b8ab5f0a4dcd381e2453a77ee8b115afef8ce1'
entries=[
    (23,'cubic-reader-packing-obstruction','85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914'),
    (24,'optimal-sixteen-channel-packing','5a31c8191183879f3595f8349350fb467c6f7c6f8ee6a4b03e62c45007392258'),
    (34,'linked-polynomial-packing-width-family','0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50'),
    (49,'unrestricted-binary-packing-rate','ec0f60edec414399a69382d5350dbfee78613360c1e659c9354c1da8becc1da1'),
    (93,'binary-field-packing-odd-degree-obstruction','b8be82b2c874352f514578e03c52ec7bc2234bd5538b94117ead6090604a537c'),
    (102,'mixed-place-reader-bound','8bdf1a1e9c53bbd56bc9eed46c68a6d4213457f5cda54fa42a13de9273cf1c65')]
sha=lambda b:hashlib.sha256(b).hexdigest();rows=[];used=set();imports={line.removeprefix('import ') for line in full.decode().splitlines() if line.startswith('import ')}
for pr,stem,digest in entries:
    ref=archive if pr==102 else canonical;path=f'research/artifacts/{stem}.json';raw=subprocess.check_output(['git','-C',repo,'show',f'{ref}:{path}']);assert sha(raw)==digest,(pr,'artifact hash changed');art=json.loads(raw);src=art['source'].strip('\n').encode();assert full.count(src)==1,(pr,'missing or duplicated source');assert set(art['imports'])<=imports,(pr,'missing imports');used.update(dep['bundle_hash'] for dep in art['dependencies']);rows.append(dict(pr=pr,gitCommit=ref,path=path,bundleSHA256=digest,sourceSHA256=sha(src),selected=art['theorem'],canonicalArtifact=pr!=102))
assert used<={r['bundleSHA256'] for r in rows},'missing transitive dependency'
print(json.dumps(dict(replaySHA256=sha(full),sources=rows,allDeclaredDependenciesIncluded=True,scope='Source inclusion and direct Mathlib imports only. #102 is its archived formal draft, not its credited note. This does not check WordCover or confer hosted verification.'),indent=2))
