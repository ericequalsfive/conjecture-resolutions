import ConjRes.Reflection23.Reduced
import ConjRes.Reflection.Counting

open ConjRes.Reflection

namespace ConjRes.Reflection23.Ord

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def nextStateRow (q : Fin 15) : ℕ :=
  (if q.val < 7 then (if q.val < 3 then (if q.val < 1 then 0x210 else (if q.val < 2 then 0x543 else 0x876)) else (if q.val < 5 then (if q.val < 4 then 0xaa9 else 0xdcb) else (if q.val < 6 then 0xaee else 0xaaa))) else (if q.val < 11 then (if q.val < 9 then (if q.val < 8 then 0xaaa else 0x8aa) else (if q.val < 10 then 0xaa9 else 0xaaa)) else (if q.val < 13 then (if q.val < 12 then 0xaaa else 0xdcb) else (if q.val < 14 then 0xaee else 0xaaa))))

def nextState (q : Fin 15) (a : Digit) : Fin 15 :=
  entry 15 (nextStateRow q) (a.val) 4


def active (s : Fin 15) : List (Fin 28) :=
  (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then [0, 2, 4, 9, 11] else (if s.val < 2 then [3, 5, 7, 8, 12, 13, 16, 18, 18, 20] else [7, 7, 8, 10, 10, 14, 17, 18, 19, 19, 21])) else (if s.val < 5 then (if s.val < 4 then [7, 7, 8, 8, 10, 10, 10, 10, 13, 14, 18, 19, 22] else [5, 7, 8, 8, 10, 10, 10, 14, 16, 18, 18, 19, 20, 23]) else (if s.val < 6 then [7, 7, 8, 10, 10, 10, 14, 15, 18, 18, 19, 19, 24, 27] else [7, 7, 8, 8, 10, 10, 14, 18, 18, 19, 19, 25, 27]))) else (if s.val < 11 then (if s.val < 9 then (if s.val < 8 then [7, 7, 8, 8, 10, 10, 10, 14, 18, 18, 19, 19, 25, 27] else [7, 7, 8, 8, 10, 10, 10, 10, 14, 18, 19, 19, 26, 27]) else (if s.val < 10 then [7, 7, 8, 8, 10, 10, 10, 10, 13, 14, 18, 18, 19, 27] else [7, 7, 8, 8, 10, 10, 10, 10, 14, 14, 18, 18, 19, 19, 27])) else (if s.val < 13 then (if s.val < 12 then [7, 7, 8, 8, 10, 10, 10, 10, 14, 14, 18, 19, 19, 22] else [5, 7, 8, 8, 10, 10, 10, 10, 14, 16, 18, 18, 19, 20, 23]) else (if s.val < 14 then [7, 7, 8, 10, 10, 10, 10, 14, 15, 18, 18, 19, 19, 24, 27] else [7, 7, 8, 8, 10, 10, 10, 14, 18, 18, 19, 19, 25, 27]))))

def bias (s : Fin 15) : ℤ :=
  (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 0 else (if s.val < 2 then -3 else -5)) else (if s.val < 5 then -7 else (if s.val < 6 then -7 else -6))) else (if s.val < 11 then (if s.val < 9 then (if s.val < 8 then -7 else -8) else (if s.val < 10 then -7 else -8)) else (if s.val < 13 then -8 else (if s.val < 14 then -8 else -7))))

def clip (s : Fin 15) : ℕ :=
  (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 0 else (if s.val < 2 then 1 else 2)) else (if s.val < 5 then (if s.val < 4 then 3 else 4) else (if s.val < 6 then 5 else 6))) else (if s.val < 11 then (if s.val < 9 then (if s.val < 8 then 7 else 8) else 8) else 8))

def ones (s : Fin 15) (a : Digit) := field (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 0x30100 else (if s.val < 2 then 0xa0602 else 0xf0c09)) else (if s.val < 5 then (if s.val < 4 then 0x15110e else 0x15110d) else (if s.val < 6 then 0x15120e else 0x120e0a))) else (if s.val < 11 then (if s.val < 9 then (if s.val < 8 then 0x15110d else 0x181410) else (if s.val < 10 then 0x15110e else 0x181410)) else (if s.val < 13 then 0x181410 else (if s.val < 14 then 0x181511 else 0x15110d)))) a.val 8

def zeros (s : Fin 15) (a : Digit) := field (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 0x1040a else (if s.val < 2 then 0x60a0f else 0x4070b)) else (if s.val < 5 then (if s.val < 4 then 0x3070b else 0x60a0f) else 0x60a0e)) else (if s.val < 11 then (if s.val < 9 then (if s.val < 8 then 0x60a0e else 0x4070b) else 0x60a0e) else (if s.val < 13 then (if s.val < 12 then 0x3070b else 0x60a0f) else 0x60a0e))) a.val 8

def census : Census (Fin 28) (Fin 15) where
  trans := trans
  accept := accept
  root := 0
  yes := 1
  no := 6
  slope := 4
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

theorem correction : ∀ s, 7 ≤ census.clip s → census.adjusted s [] = -5 := by
  simp only [Census.adjusted, List.length_nil, pow_zero, mul_one, mass, weight]
  decide

theorem formula (w : List Digit) (hw : 7 ≤ read id w) :
    weight trans accept 0 (0::0::w) = 4*(read id w : ℤ) + (-5) := by
  have h := census.padded w
  rw [correction _ (by rw [census.clipped]; omega)] at h
  exact h

end ConjRes.Reflection23.Ord
