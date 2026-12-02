import ConjRes.Reflection23.Reduced
import ConjRes.Reflection.Counting

open ConjRes.Reflection

namespace ConjRes.Reflection23.Refl

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def nextStateRow (q : Fin 19) : ℕ :=
  (if q.val < 9 then (if q.val < 4 then (if q.val < 2 then (if q.val < 1 then 0x820 else 0x1483) else (if q.val < 3 then 0x20e6 else 0x2909)) else (if q.val < 6 then (if q.val < 5 then 0x358b else 0x21ee) else (if q.val < 7 then 0x4109 else 0x4631))) else (if q.val < 14 then (if q.val < 11 then 0x4631 else (if q.val < 12 then 0x4a31 else (if q.val < 13 then 0x358b else 0x21ee))) else (if q.val < 16 then (if q.val < 15 then 0x4109 else 0x4631) else 0x4631)))

def nextState (q : Fin 19) (a : Digit) : Fin 19 :=
  entry 19 (nextStateRow q) (a.val) 5


def active (s : Fin 19) : List (Fin 48) :=
  (if s.val < 9 then (if s.val < 4 then (if s.val < 2 then (if s.val < 1 then [0, 3, 5, 12, 18] else [1, 4, 6, 10, 13, 19, 21, 27, 29, 36]) else (if s.val < 3 then [7, 10, 11, 14, 20, 22, 26, 28, 30, 37] else [8, 8, 10, 10, 11, 15, 17, 23, 30, 31, 38])) else (if s.val < 6 then (if s.val < 5 then [8, 8, 8, 10, 11, 11, 16, 21, 24, 27, 29, 32, 33, 36, 39] else [8, 8, 8, 8, 10, 11, 20, 22, 25, 26, 29, 30, 34, 38, 42]) else (if s.val < 7 then [8, 8, 8, 10, 10, 11, 20, 23, 29, 30, 33, 35, 38, 43] else (if s.val < 8 then [8, 8, 10, 10, 11, 20, 23, 29, 30, 34, 38, 41, 44] else [8, 8, 8, 10, 10, 11, 11, 14, 20, 29, 30, 33, 35, 38, 40])))) else (if s.val < 14 then (if s.val < 11 then (if s.val < 10 then [8, 8, 10, 10, 11, 11, 15, 20, 29, 30, 34, 38, 40, 44] else [8, 8, 8, 10, 10, 11, 11, 15, 20, 30, 34, 38, 40, 45]) else (if s.val < 12 then [8, 8, 8, 8, 10, 10, 11, 11, 17, 30, 33, 38, 40, 46] else (if s.val < 13 then [8, 8, 8, 8, 10, 11, 11, 16, 21, 24, 27, 29, 33, 36, 39, 47] else [8, 8, 8, 8, 10, 11, 20, 22, 25, 26, 29, 30, 34, 38, 42]))) else (if s.val < 16 then (if s.val < 15 then [8, 8, 8, 10, 10, 11, 20, 23, 29, 30, 33, 35, 38, 43] else [8, 8, 10, 10, 11, 20, 23, 29, 30, 34, 38, 41, 44]) else (if s.val < 17 then [8, 8, 8, 10, 10, 11, 11, 15, 20, 29, 30, 34, 35, 38, 40] else (if s.val < 18 then [8, 8, 8, 8, 10, 10, 11, 11, 20, 29, 30, 33, 34, 35, 38, 40] else [8, 8, 8, 8, 10, 10, 11, 11, 20, 30, 33, 34, 38, 40, 45])))))

def bias (s : Fin 19) : ℤ :=
  (if s.val < 9 then (if s.val < 4 then (if s.val < 2 then (if s.val < 1 then 0 else -3) else (if s.val < 3 then -4 else -6)) else (if s.val < 6 then -8 else (if s.val < 7 then -7 else (if s.val < 8 then -6 else -8)))) else (if s.val < 14 then (if s.val < 11 then (if s.val < 10 then -7 else -8) else (if s.val < 12 then -9 else (if s.val < 13 then -9 else -8))) else (if s.val < 16 then (if s.val < 15 then -7 else -6) else (if s.val < 17 then -8 else -9))))

def clip (s : Fin 19) : ℕ :=
  (if s.val < 9 then (if s.val < 4 then (if s.val < 2 then (if s.val < 1 then 0 else 1) else (if s.val < 3 then 2 else 3)) else (if s.val < 6 then (if s.val < 5 then 4 else 5) else (if s.val < 7 then 6 else (if s.val < 8 then 7 else 8)))) else 8)

def ones (s : Fin 19) (a : Digit) := field (if s.val < 9 then (if s.val < 4 then (if s.val < 2 then (if s.val < 1 then 0x20000 else 0x70403) else (if s.val < 3 then 0xa0905 else 0x100d0b)) else (if s.val < 6 then (if s.val < 5 then 0x16120f else 0x161511) else (if s.val < 7 then 0x13100e else (if s.val < 8 then 0xf0c09 else 0x15120f)))) else (if s.val < 14 then (if s.val < 11 then (if s.val < 10 then 0x120f0c else 0x15120f) else (if s.val < 12 then 0x181512 else (if s.val < 13 then 0x191512 else 0x161511))) else (if s.val < 16 then (if s.val < 15 then 0x13100e else 0xf0c09) else (if s.val < 17 then 0x15120f else 0x181512)))) a.val 8

def zeros (s : Fin 19) (a : Digit) := field (if s.val < 9 then (if s.val < 4 then (if s.val < 2 then (if s.val < 1 then 0x3050a else 0x80b10) else (if s.val < 3 then 0x5080b else 0x30508)) else (if s.val < 6 then (if s.val < 5 then 0x80b10 else 0x80b0e) else 0x80b0e)) else (if s.val < 14 then (if s.val < 11 then (if s.val < 10 then 0x80b0e else 0x5080b) else (if s.val < 12 then 0x30508 else (if s.val < 13 then 0x80b10 else 0x80b0e))) else (if s.val < 16 then 0x80b0e else (if s.val < 17 then 0x80b0e else (if s.val < 18 then 0x80b0e else 0x5080b))))) a.val 8

def census : Census (Fin 48) (Fin 19) where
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

theorem correction : ∀ s, 8 ≤ census.clip s → census.adjusted s [] = -4 := by
  simp only [Census.adjusted, List.length_nil, pow_zero, mul_one, mass, weight]
  decide

theorem formula (w : List Digit) (hw : 8 ≤ read id w) :
    weight trans accept 0 (0::0::w) = 3*(read id w : ℤ) + (-4) := by
  have h := census.padded w
  rw [correction _ (by rw [census.clipped]; omega)] at h
  exact h

end ConjRes.Reflection23.Refl
