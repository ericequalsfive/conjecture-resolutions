import ConjRes.Reflection.Reduced
import ConjRes.Reflection.Counting

namespace ConjRes.Reflection.Joint.Refl

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def nextStateRow (q : Fin 15) : ℕ :=
  (if q.val < 7 then (if q.val < 3 then (if q.val < 1 then 0x210 else (if q.val < 2 then 0x543 else 0x876)) else (if q.val < 5 then (if q.val < 4 then 0x988 else 0xcba) else (if q.val < 6 then 0x8ed else 0x888))) else (if q.val < 11 then (if q.val < 9 then 0x888 else (if q.val < 10 then 0x888 else 0x988)) else (if q.val < 13 then (if q.val < 12 then 0xcba else 0x8ed) else 0x888)))

def nextState (q : Fin 15) (a : Digit) : Fin 15 :=
  entry 15 (nextStateRow q) (a.val) 4


def active (s : Fin 15) : List (Fin 38) :=
  (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then [0, 3, 5, 12, 18] else (if s.val < 2 then [1, 4, 6, 10, 13, 18, 19, 21, 25, 27] else [7, 10, 11, 14, 20, 22, 24, 26, 28, 32])) else (if s.val < 5 then (if s.val < 4 then [8, 10, 10, 11, 15, 17, 22, 28, 29, 32] else [8, 10, 11, 11, 15, 16, 18, 19, 21, 23, 25, 27, 30]) else (if s.val < 6 then [8, 10, 11, 14, 20, 22, 24, 27, 28, 32, 34] else [8, 10, 10, 11, 15, 20, 22, 27, 28, 31, 32, 35]))) else (if s.val < 11 then (if s.val < 9 then (if s.val < 8 then [10, 10, 11, 14, 20, 22, 27, 28, 31, 32, 33] else [10, 10, 11, 11, 14, 15, 20, 22, 27, 28, 31, 32]) else (if s.val < 10 then [10, 10, 11, 11, 14, 15, 20, 22, 28, 32, 36] else [10, 10, 11, 11, 15, 17, 22, 28, 32, 37])) else (if s.val < 13 then (if s.val < 12 then [10, 11, 11, 15, 16, 18, 19, 21, 23, 25, 27, 30] else [10, 11, 14, 20, 22, 24, 27, 28, 32, 34]) else (if s.val < 14 then [10, 10, 11, 15, 20, 22, 27, 28, 31, 32, 35] else [10, 10, 11, 14, 20, 22, 27, 28, 31, 32, 33]))))

def bias (s : Fin 15) : ℤ :=
  (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 0 else (if s.val < 2 then -3 else -4)) else (if s.val < 5 then (if s.val < 4 then -5 else -6) else (if s.val < 6 then -4 else -5))) else (if s.val < 11 then (if s.val < 9 then (if s.val < 8 then -4 else -5) else -5) else (if s.val < 13 then (if s.val < 12 then -5 else -3) else -4)))

def clip (s : Fin 15) : ℕ :=
  (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 0 else (if s.val < 2 then 1 else 2)) else (if s.val < 5 then (if s.val < 4 then 3 else 4) else (if s.val < 6 then 5 else 6))) else (if s.val < 11 then (if s.val < 9 then (if s.val < 8 then 7 else 8) else 8) else 8))

def ones (s : Fin 15) (a : Digit) : ℕ := field (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 0x20000 else (if s.val < 2 then 0xb0604 else 0xd0b07)) else (if s.val < 5 then (if s.val < 4 then 0x100d0a else 0x15100d) else (if s.val < 6 then 0xd0b08 else 0x100d0a))) else (if s.val < 11 then (if s.val < 9 then (if s.val < 8 then 0xd0a07 else 0x100d0a) else 0x100d0a) else (if s.val < 13 then (if s.val < 12 then 0x120d0a else 0xa0805) else 0xd0a07))) a.val 8

def zeros (s : Fin 15) (a : Digit) : ℕ := field (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 0x3050a else (if s.val < 2 then 0x80b10 else 0x5080b)) else (if s.val < 5 then (if s.val < 4 then 0x30508 else 0x80b10) else 0x80b0e)) else (if s.val < 11 then (if s.val < 9 then 0x80b0e else (if s.val < 10 then 0x5080b else 0x30508)) else (if s.val < 13 then (if s.val < 12 then 0x80b10 else 0x80b0e) else 0x80b0e))) a.val 8

def census : Census (Fin 38) (Fin 15) where
  trans := trans
  accept := accept
  root := 0
  yes := 2
  no := 9
  slope := 3
  init := 0
  next := nextState
  active := active
  bias := bias
  clip := clip
  ones := ones
  zeros := zeros
  initialZeros := 4
  absorbedYes := by decide
  absorbedNo := by decide
  acceptYes := by decide
  acceptNo := by decide
  pad := by decide
  startBias := by decide
  startClip := by decide
  update := by decide
  updateBias := by decide
  updateClip := by decide

theorem correction : ∀ s, 8 ≤ census.clip s → census.adjusted s [] = 0 := by
  simp only [Census.adjusted, List.length_nil, pow_zero, mul_one, mass, weight]
  decide

theorem formula (w : List Digit) (hw : 8 ≤ read id w) :
    weight trans accept 0 (0::0::w) = 3*(read id w : ℤ) + (0) := by
  have h := census.padded w
  rw [correction _ (by rw [census.clipped]; omega)] at h
  exact h

end ConjRes.Reflection.Joint.Refl
