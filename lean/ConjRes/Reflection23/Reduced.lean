import ConjRes.Reflection.Tables

open ConjRes.Reflection

namespace ConjRes.Reflection23

set_option maxRecDepth 16000
set_option maxHeartbeats 0

namespace Ord

def transRow (q : Fin 28) : ℕ :=
  (if q.val < 14 then (if q.val < 7 then (if q.val < 3 then (if q.val < 1 then 0x12902310420 else (if q.val < 2 then 0x10842108421 else 0xa4250731cc6)) else (if q.val < 5 then (if q.val < 4 then 0x10842150548 else 0x6319cd3298b) else (if q.val < 6 then 0xa41de570421 else 0x6318c6318c6))) else (if q.val < 10 then (if q.val < 8 then 0xa41d0731cc6 else (if q.val < 9 then 0x10a82a52948 else 0x1391a3031cc6)) else (if q.val < 12 then (if q.val < 11 then 0x10842108421 else 0x1391a4635686) else (if q.val < 13 then 0x10a821986f6 else 0x6319ce68672)))) else (if q.val < 21 then (if q.val < 17 then (if q.val < 15 then 0x6319ce70421 else (if q.val < 16 then 0x10a82108421 else 0x631b1031cc6)) else (if q.val < 19 then (if q.val < 18 then 0x1391b59ca948 else 0x1391a46318c6) else (if q.val < 20 then 0x10842198672 else 0x6318c636e86))) else (if q.val < 24 then (if q.val < 22 then 0x6318c636f7b else (if q.val < 23 then 0x1391a4636f7b else 0x108421986f6)) else (if q.val < 26 then (if q.val < 25 then 0x6319d9ca948 else 0x6319ce70421) else (if q.val < 27 then 0x1391b4e70421 else 0x6318c636f7b)))))

def trans (q : Fin 28) (a : INd) : Fin 28 :=
  entry 28 (transRow q) (pairIdx a) 5


def accept (q : Fin 28) := (0xcc0c023 : ℕ).testBit q.val

end Ord

namespace Refl

def transRow (q : Fin 48) : ℕ :=
  (if q.val < 24 then (if q.val < 12 then (if q.val < 6 then (if q.val < 3 then (if q.val < 1 then 0x71850840c2040 else (if q.val < 2 then 0x8088088082082 else 0x2082082082082)) else (if q.val < 4 then 0xe34c2ca24a249 else (if q.val < 5 then 0x20910903c220b else 0x92495952544d2))) else (if q.val < 9 then (if q.val < 7 then 0x82ca6585c2082 else (if q.val < 8 then 0x2088082082082 else 0x2082082082082)) else (if q.val < 10 then 0x9249249249249 else (if q.val < 11 then 0x82ca2ca24a249 else 0x208808820820b)))) else (if q.val < 18 then (if q.val < 15 then (if q.val < 13 then 0x1e74971b25a249 else (if q.val < 14 then 0x2284808878881f else 0x92638e2861082)) else (if q.val < 16 then 0x22842082082082 else (if q.val < 17 then 0x2091090842082 else 0x20940942548e2))) else (if q.val < 21 then (if q.val < 19 then 0x9249249265909 else (if q.val < 20 then 0x92492492499e6 else 0x2094094254249)) else (if q.val < 22 then 0x9249595254249 else (if q.val < 23 then 0x9249a175c8082 else 0x9249a28a02082))))) else (if q.val < 36 then (if q.val < 30 then (if q.val < 27 then (if q.val < 25 then 0x82ca658a02082 else (if q.val < 26 then 0x2088082082082 else 0xea4a2ca24a249)) else (if q.val < 28 then 0x9249a9b25a249 else (if q.val < 29 then 0x1e749749249b2b else 0x1e749749249249))) else (if q.val < 33 then (if q.val < 31 then 0x208208278279d else (if q.val < 32 then 0x1e76cb4e3cf20b else 0x2082082782bee)) else (if q.val < 34 then 0x22842082082082 else (if q.val < 35 then 0x92638e2861082 else 0x92492492498e2)))) else (if q.val < 42 then (if q.val < 39 then (if q.val < 37 then 0x9249249266909 else 0x92492492669a6) else (if q.val < 40 then 0x92492492499e6 else (if q.val < 41 then 0x9249a28a02082 else 0x2284808820820b))) else (if q.val < 45 then (if q.val < 43 then 0x9249249249b2b else (if q.val < 44 then 0x926c8ce3cf20b else 0x92492492498e2)) else (if q.val < 46 then 0x1e7497492498e2 else (if q.val < 47 then 0x1e763b62861082 else 0x2082082782bee))))))

def trans (q : Fin 48) (a : INd) : Fin 48 :=
  entry 48 (transRow q) (pairIdx a) 6


def accept (q : Fin 48) := (0xe1ce03430047 : ℕ).testBit q.val

end Refl

end ConjRes.Reflection23
