import ConjRes.Reflection.Reduced
import ConjRes.Reflection.Counting

namespace ConjRes.Reflection.Joint.Ord

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def nextStateRow (q : Fin 14) : ℕ :=
  (if q.val < 7 then (if q.val < 3 then (if q.val < 1 then 0x210 else (if q.val < 2 then 0x543 else 0x876)) else (if q.val < 5 then (if q.val < 4 then 0xaa9 else 0xdcb) else 0xaaa)) else (if q.val < 10 then (if q.val < 8 then 0xaaa else (if q.val < 9 then 0x8aa else 0xaa9)) else (if q.val < 12 then 0xaaa else (if q.val < 13 then 0xdcb else 0xaaa))))

def nextState (q : Fin 14) (a : Digit) : Fin 14 :=
  entry 14 (nextStateRow q) (a.val) 4


def active (s : Fin 14) : List (Fin 22) :=
  (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then [0, 2, 4, 8, 9] else (if s.val < 2 then [3, 3, 5, 7, 10, 11, 13, 15, 15, 17] else [3, 7, 7, 12, 14, 15, 16, 16, 18])) else (if s.val < 5 then (if s.val < 4 then [3, 3, 7, 7, 11, 12, 15, 16, 19] else [3, 3, 5, 7, 10, 12, 13, 15, 15, 16, 17]) else (if s.val < 6 then [3, 7, 7, 12, 15, 15, 16, 16, 18, 20] else [3, 3, 7, 7, 12, 12, 15, 15, 16, 16, 18]))) else (if s.val < 10 then (if s.val < 8 then [3, 3, 7, 7, 12, 12, 15, 15, 16, 16, 18] else (if s.val < 9 then [3, 3, 7, 7, 12, 15, 16, 16, 18, 21] else [3, 3, 7, 7, 11, 12, 15, 15, 16, 18])) else (if s.val < 12 then (if s.val < 11 then [3, 3, 7, 7, 12, 12, 15, 15, 16, 16, 18] else [3, 3, 7, 7, 12, 12, 15, 16, 16, 19]) else (if s.val < 13 then [3, 3, 5, 7, 10, 12, 13, 15, 15, 16, 17] else [3, 7, 7, 12, 15, 15, 16, 16, 18, 20]))))

def bias (s : Fin 14) : ℤ :=
  (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 0 else -3) else (if s.val < 5 then (if s.val < 4 then -3 else -4) else (if s.val < 6 then -3 else -4))) else (if s.val < 10 then (if s.val < 8 then -4 else (if s.val < 9 then -4 else -3)) else (if s.val < 12 then -4 else (if s.val < 13 then -4 else -3))))

def clip (s : Fin 14) : ℕ :=
  (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 0 else (if s.val < 2 then 1 else 2)) else (if s.val < 5 then (if s.val < 4 then 3 else 4) else (if s.val < 6 then 5 else 6))) else (if s.val < 10 then (if s.val < 8 then 7 else 8) else 8))

def ones (s : Fin 14) (a : Digit) : ℕ := field (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 0x50100 else (if s.val < 2 then 0xe0906 else 0xd0905)) else (if s.val < 5 then (if s.val < 4 then 0xd0906 else 0x110c08) else (if s.val < 6 then 0xd0905 else 0x100c08))) else (if s.val < 10 then (if s.val < 8 then 0x100c08 else (if s.val < 9 then 0x100c08 else 0xd0906)) else (if s.val < 12 then 0x100c08 else (if s.val < 13 then 0x110c08 else 0xd0905)))) a.val 8

def zeros (s : Fin 14) (a : Digit) : ℕ := field (if s.val < 7 then (if s.val < 3 then (if s.val < 1 then 0x1040a else (if s.val < 2 then 0x60a0f else 0x4070b)) else (if s.val < 5 then (if s.val < 4 then 0x3070b else 0x60a0f) else 0x60a0e)) else (if s.val < 10 then (if s.val < 8 then 0x60a0e else (if s.val < 9 then 0x4070b else 0x60a0e)) else (if s.val < 12 then (if s.val < 11 then 0x60a0e else 0x3070b) else (if s.val < 13 then 0x60a0f else 0x60a0e)))) a.val 8

def census : Census (Fin 22) (Fin 14) where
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

theorem correction : ∀ s, 1 ≤ census.clip s → census.adjusted s [] = -1 := by
  simp only [Census.adjusted, List.length_nil, pow_zero, mul_one, mass, weight]
  decide

theorem formula (w : List Digit) (hw : 1 ≤ read id w) :
    weight trans accept 0 (0::0::w) = 4*(read id w : ℤ) + (-1) := by
  have h := census.padded w
  rw [correction _ (by rw [census.clipped]; omega)] at h
  exact h

end ConjRes.Reflection.Joint.Ord
