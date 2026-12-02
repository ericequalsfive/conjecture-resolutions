import ConjRes.Reflection.Tables

namespace ConjRes.Reflection.Joint

namespace Ord

def transRow (q : Fin 22) : ℕ :=
  (if q.val < 11 then (if q.val < 5 then (if q.val < 2 then (if q.val < 1 then 0x12902310420 else 0x10842108421) else (if q.val < 3 then 0x11a06731cc6 else (if q.val < 4 then 0x10842108423 else 0x63198b30549))) else (if q.val < 8 then (if q.val < 6 then 0x119c2560421 else (if q.val < 7 then 0x6318c6318c6 else 0x119c6731cc6)) else (if q.val < 9 then 0x10799cd31cc6 else (if q.val < 10 then 0x10799e634a26 else 0x10842180553)))) else (if q.val < 16 then (if q.val < 13 then (if q.val < 12 then 0x63198c5860f else 0x63198c60421) else (if q.val < 14 then 0x631a8d31cc6 else (if q.val < 15 then 0x1079aac60423 else 0x10799e6318c6))) else (if q.val < 19 then (if q.val < 17 then 0x1084218060f else (if q.val < 18 then 0x6318c634a26 else 0x6318c634a52)) else (if q.val < 20 then 0x10799e634a52 else (if q.val < 21 then 0x63198c60423 else 0x1079aac60421)))))

def trans (q : Fin 22) (a : INd) : Fin 22 :=
  entry 22 (transRow q) (pairIdx a) 5


def accept (q : Fin 22) := (0x2c1423 : ℕ).testBit q.val

end Ord

namespace Refl

def transRow (q : Fin 38) : ℕ :=
  (if q.val < 19 then (if q.val < 9 then (if q.val < 4 then (if q.val < 2 then (if q.val < 1 then 0x71850840c2040 else 0x2088088082082) else (if q.val < 3 then 0x2082082082082 else 0xe34c2ca24a249)) else (if q.val < 6 then (if q.val < 5 then 0x20910903c208b else 0x92495952544d2) else (if q.val < 7 then 0x82ca097582082 else (if q.val < 8 then 0x2088082082082 else 0x2082082082082)))) else (if q.val < 14 then (if q.val < 11 then (if q.val < 10 then 0x9249249249249 else 0x22ca2ca24a249) else (if q.val < 12 then 0x208208208208b else (if q.val < 13 then 0x1c6c9699258249 else 0xe3c208270279d))) else (if q.val < 16 then (if q.val < 15 then 0x925f7ce3cf082 else 0xe3c2082082082) else (if q.val < 17 then 0x20910903c2082 else (if q.val < 18 then 0x20940942547ce else 0x9249249260489))))) else (if q.val < 28 then (if q.val < 23 then (if q.val < 21 then (if q.val < 20 then 0x92492492494e0 else 0x2094094254249) else (if q.val < 22 then 0x9249595254249 else 0x9249596582082)) else (if q.val < 25 then (if q.val < 24 then 0x22ca097582082 else 0xe84a2ca24a249) else (if q.val < 26 then 0x9249899258249 else (if q.val < 27 then 0x1c6c96c92497e3 else 0x1c6c96c9249249)))) else (if q.val < 33 then (if q.val < 30 then (if q.val < 29 then 0x208208270271b else 0x1c6df90e3cf08b) else (if q.val < 31 then 0x20820827027a5 else (if q.val < 32 then 0x92492492497ce else 0x9249249260820))) else (if q.val < 35 then (if q.val < 34 then 0xe3c208208208b else 0x92492492497e3) else (if q.val < 36 then 0x925f7ce3cf08b else (if q.val < 37 then 0x1c6c96c92497ce else 0x1c6df90e3cf082))))))

def trans (q : Fin 38) (a : INd) : Fin 38 :=
  entry 38 (transRow q) (pairIdx a) 6


def accept (q : Fin 38) := (0x31c0cbc047 : ℕ).testBit q.val

end Refl

end ConjRes.Reflection.Joint
