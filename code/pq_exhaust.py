# Exhaustive check: perfect quaternary sequences (circulant BH(n,4)) of length n, first entry fixed to 1.
import numpy as np, itertools, sys
U=np.array([1,1j,-1,-1j])
for n in [int(a) for a in sys.argv[1:]]:
    idx=np.array(list(itertools.product(range(4),repeat=n-1)),dtype=np.int8)
    seq=np.concatenate([np.ones((len(idx),1),complex),U[idx]],axis=1)
    F=np.fft.fft(seq,axis=1)
    ok=np.all(np.abs(np.abs(F)**2-n)<1e-6,axis=1)   # perfect <=> |DFT|^2 = n everywhere
    print(f"n={n}: {len(idx)} sequences, perfect: {int(ok.sum())}")
    assert int(ok.sum()) == {2: 2, 4: 8, 8: 32}.get(n, 0)
