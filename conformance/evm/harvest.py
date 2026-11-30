import sys,re,json,os,hashlib,collections
"""Collect the opcodes of runtimeHex literals in Statement.lean and Final.lean files under ROOTs.

    python3 harvest.py ROOT... > raw.json
"""
NAMES={0x00:'STOP',0x01:'ADD',0x02:'MUL',0x03:'SUB',0x04:'DIV',0x05:'SDIV',0x06:'MOD',0x07:'SMOD',0x08:'ADDMOD',0x09:'MULMOD',0x0a:'EXP',0x0b:'SIGNEXTEND',
0x10:'LT',0x11:'GT',0x12:'SLT',0x13:'SGT',0x14:'EQ',0x15:'ISZERO',0x16:'AND',0x17:'OR',0x18:'XOR',0x19:'NOT',0x1a:'BYTE',0x1b:'SHL',0x1c:'SHR',0x1d:'SAR',0x1e:'CLZ',
0x20:'KECCAK256',0x30:'ADDRESS',0x31:'BALANCE',0x32:'ORIGIN',0x33:'CALLER',0x34:'CALLVALUE',0x35:'CALLDATALOAD',0x36:'CALLDATASIZE',0x37:'CALLDATACOPY',0x38:'CODESIZE',0x39:'CODECOPY',0x3a:'GASPRICE',0x3b:'EXTCODESIZE',0x3c:'EXTCODECOPY',0x3d:'RETURNDATASIZE',0x3e:'RETURNDATACOPY',0x3f:'EXTCODEHASH',
0x40:'BLOCKHASH',0x41:'COINBASE',0x42:'TIMESTAMP',0x43:'NUMBER',0x44:'PREVRANDAO',0x45:'GASLIMIT',0x46:'CHAINID',0x47:'SELFBALANCE',0x48:'BASEFEE',0x49:'BLOBHASH',0x4a:'BLOBBASEFEE',
0x50:'POP',0x51:'MLOAD',0x52:'MSTORE',0x53:'MSTORE8',0x54:'SLOAD',0x55:'SSTORE',0x56:'JUMP',0x57:'JUMPI',0x58:'PC',0x59:'MSIZE',0x5a:'GAS',0x5b:'JUMPDEST',0x5c:'TLOAD',0x5d:'TSTORE',0x5e:'MCOPY',0x5f:'PUSH0',
0xa0:'LOG0',0xa1:'LOG1',0xa2:'LOG2',0xa3:'LOG3',0xa4:'LOG4',0xf0:'CREATE',0xf1:'CALL',0xf2:'CALLCODE',0xf3:'RETURN',0xf4:'DELEGATECALL',0xf5:'CREATE2',0xfa:'STATICCALL',0xfd:'REVERT',0xfe:'INVALID',0xff:'SELFDESTRUCT'}
for i in range(32): NAMES[0x60+i]=f'PUSH{i+1}'
for i in range(16): NAMES[0x80+i]=f'DUP{i+1}'; NAMES[0x90+i]=f'SWAP{i+1}'
def ops(code):
    i=0;out=[]
    while i<len(code):
        b=code[i]; out.append(b)
        i+= 1+(b-0x5f if 0x60<=b<=0x7f else 0)
    return out
seen={}
for root in sys.argv[1:]:
    for dp,dn,fn in os.walk(root):
        for f in fn:
            if f not in ('Statement.lean','Final.lean'): continue
            t=open(os.path.join(dp,f),errors='replace').read()
            for m in re.finditer(r'def runtimeHex\s*:\s*String\s*:=\s*"([0-9a-fA-F]*)"',t):
                h=m.group(1).lower(); seen.setdefault(h,set()).add(os.path.relpath(os.path.join(dp,f),root).split('/Certified/')[0])
cnt=collections.Counter(); per=collections.Counter()
for h in seen:
    o=ops(bytes.fromhex(h)); s=set(o)
    for x in s: per[x]+=1
    for x in o: cnt[x]+=1
res={'runtimes':len(seen),'opcodes':{NAMES.get(k,hex(k)):{'byte':hex(k),'runtimes':per[k],'occurrences':cnt[k]} for k in sorted(per)},
     'sources':{hashlib.sha256(bytes.fromhex(h)).hexdigest()[:16]:{'bytes':len(h)//2,'from':sorted(v)} for h,v in seen.items()}}
json.dump(res,sys.stdout,indent=1)
