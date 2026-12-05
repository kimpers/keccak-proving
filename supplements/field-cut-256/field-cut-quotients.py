"""Produce and independently replay a direct certificate: g*q=L²·p over F₂[X]. No factorization."""
from hashlib import sha256
from pathlib import Path
import json

# Numeric labels are the order in the Lean statement (slot 0 means no residual place).
slots=(1,19,25,31,37,41,47,55,59,61,67,73,87,91,97,103,109,115,117,131,137,143,145,157,167,171,185,191,193,203,211,213,229,239,241,247,253)
def product(x,y):
    v=0
    while x:
        if x&1:v^=y
        x>>=1;y<<=1
    return v

def quotient(a,b):
    q=0
    while a.bit_length()>=b.bit_length():
        h=a.bit_length()-b.bit_length();q|=1<<h;a^=b<<h
    return q,a

L=product(980,700);targets=[product(product(L,L),p) for p in slots]
rows=[]
for g in range(1,256):
    for s,t in enumerate(targets):
        q,r=quotient(t,g)
        if r==0:rows.append((s,q));break
    else:raise ValueError(g)
# Fixed-size, headerless records. Word g=i+1; one slot byte, five little-endian quotient bytes.
cert=b''.join(bytes([s])+q.to_bytes(5,'little') for s,q in rows)
assert len(cert)==1530

def replay(data):
    if len(data)!=255*6:return False
    for i in range(255):
        s=data[6*i];q=int.from_bytes(data[6*i+1:6*i+6],'little')
        if s>=len(targets) or product(i+1,q)!=targets[s]:return False
    return True
assert replay(cert) and not replay(cert[:-1]);assert set(s for s,_ in rows)==set(range(37))
for i in range(255):
    broken=bytearray(cert);broken[6*i+1]^=1;assert not replay(broken)
p=Path(__file__).resolve().parent;(p/'field-cut-quotients.bin').write_bytes(cert)
print(json.dumps(dict(rows=len(rows),bytes=len(cert),sha256=sha256(cert).hexdigest(),maxQuotientBits=max(q.bit_length() for _,q in rows),targetBits=max(t.bit_length() for t in targets),rejectedSingleBitMutations=255,slotsUsed=len(set(s for s,_ in rows)))))
