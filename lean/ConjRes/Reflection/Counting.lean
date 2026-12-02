import ConjRes.Reflection.Cardinality
import ConjRes.Reflection.Representatives

namespace ConjRes.Reflection

variable {Q : Type} (t : Q → INd → Q) (out : Q → Bool)

/-- Sum over the three possible next digits of the starting position. -/
def weight (q : Q) : List Digit → ℤ
  | [] => if out q then 1 else 0
  | a::w => weight (t q (0,a)) w + weight (t q (1,a)) w + weight (t q (2,a)) w
termination_by w => w.length

theorem weight_interval (q₀ : Q) (v : Bool) (spec : ∀ w : List INd,
    out (w.foldl t q₀) = true ↔ novel v (read Prod.fst w) (read Prod.snd w))
    (w : List Digit) (p : List INd) :
    weight t out (p.foldl t q₀) w =
    (intervalCount (fun i => novel v i (read Prod.snd p * 3^w.length + read id w))
      (read Prod.fst p * 3^w.length) (3^w.length) : ℤ) := by
  classical
  induction w generalizing p with
  | nil =>
    simp only [weight,List.length_nil,pow_zero,mul_one,read_nil,add_zero,interval_one]
    split_ifs <;> first | rfl | simp_all [spec]
  | cons a w ih =>
    let k := 3^w.length
    let b := read Prod.fst p * (3*k)
    let n := read Prod.snd p * (3*k) + a.val*k + read id w
    have child (d : Digit) :
        weight t out (t (p.foldl t q₀) (d,a)) w =
        (intervalCount (fun i => novel v i n) (b + d.val*k) k : ℤ) := by
      have h := ih (p ++ [(d,a)])
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,read_snoc] at h
      convert h using 2 <;> dsimp [n,b,k] <;> congr 1 <;> ring
    rw [weight,child,child,child]
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,zero_mul,one_mul,add_zero,
      List.length_cons,pow_succ,read_cons]
    have e : 3^w.length * 3 = 3*k := by dsimp [k]; ring
    rw [e]
    rw [← Nat.add_assoc]
    change _ = (intervalCount (fun i => novel v i n) b (3*k) : ℤ)
    rw [show 3*k = (k+k)+k by omega,interval_add,interval_add]
    push_cast
    congr 2 <;> congr 1 <;> omega

def mass (qs : List Q) (w : List Digit) : ℤ := (qs.map (fun q => weight t out q w)).sum

@[simp] theorem mass_nil (w : List Digit) : mass t out [] w = 0 := rfl

@[simp] theorem mass_cons (q : Q) (qs : List Q) (w : List Digit) :
    mass t out (q::qs) w = weight t out q w + mass t out qs w := rfl

theorem mass_perm {xs ys : List Q} (h : xs.Perm ys) (w : List Digit) :
    mass t out xs w = mass t out ys w := (h.map _).sum_eq

def children (qs : List Q) (a : Digit) := qs.flatMap (fun q => [t q (0,a),t q (1,a),t q (2,a)])

theorem mass_step (qs : List Q) (a : Digit) (w : List Digit) :
    mass t out qs (a::w) = mass t out (children t qs a) w := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [children,weight,ih,add_assoc]

theorem weight_sink (q : Q) (h : ∀ d a, t q (d,a) = q) (w : List Digit) :
    weight t out q w = (if out q then 1 else 0) * (3:ℤ)^w.length := by
  induction w with
  | nil => simp [weight]
  | cons a w ih => cases ho : out q <;> simp [weight,h,ih,ho,pow_succ] <;> ring

theorem mass_blocks (yes no : Q) (hy : ∀ d a, t yes (d,a) = yes)
    (hn : ∀ d a, t no (d,a) = no) (oy : out yes = true) (on : out no = false)
    (ys : List Q) (w : List Digit) (k l : ℕ) :
    mass t out (List.replicate k yes ++ List.replicate l no ++ ys) w =
    k * (3 : ℤ)^w.length + mass t out ys w := by
  simp [mass,weight_sink t out yes hy, weight_sink t out no hn,oy,on]

/-- A finite list records the nonabsorbing prefixes. The signed offset records
the contribution from the accepting sink after subtracting the linear term. -/
structure Census (Q S : Type) where
  trans : Q → INd → Q
  accept : Q → Bool
  root : Q
  yes : Q
  no : Q
  slope : ℕ
  init : S
  next : S → Digit → S
  active : S → List Q
  bias : S → ℤ
  clip : S → ℕ
  ones : S → Digit → ℕ
  zeros : S → Digit → ℕ
  initialZeros : ℕ
  absorbedYes : ∀ d a, trans yes (d,a) = yes
  absorbedNo : ∀ d a, trans no (d,a) = no
  acceptYes : accept yes = true
  acceptNo : accept no = false
  pad : (children trans (children trans [root] 0) 0).Perm
    (List.replicate initialZeros no ++ active init)
  startBias : bias init = 0
  startClip : clip init = 0
  update : ∀ s a, (children trans (active s) a).Perm
    (List.replicate (ones s a) yes ++ List.replicate (zeros s a) no ++ active (next s a))
  updateBias : ∀ s a, 3*bias s + (ones s a : ℤ) = (slope : ℤ)*a.val + bias (next s a)
  updateClip : ∀ s a, clip (next s a) = min 8 (3*clip s + a.val)

namespace Census
variable {S : Type} (c : Census Q S)

def adjusted (s : S) (w : List Digit) :=
  c.bias s * (3:ℤ)^w.length + mass c.trans c.accept (c.active s) w

theorem adj_step (s : S) (a : Digit) (w : List Digit) :
    c.adjusted s (a::w) = (c.slope : ℤ)*a.val*(3:ℤ)^w.length + c.adjusted (c.next s a) w := by
  simp only [adjusted,List.length_cons,pow_succ,mass_step]
  rw [mass_perm _ _ (c.update s a),mass_blocks _ _ _ _ c.absorbedYes c.absorbedNo c.acceptYes c.acceptNo]
  linear_combination (3:ℤ)^w.length * c.updateBias s a

theorem adj_eval (s : S) (w : List Digit) :
    c.adjusted s w = (c.slope : ℤ)*(read id w) + c.adjusted (w.foldl c.next s) [] := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih => rw [c.adj_step,ih,read_cons]; push_cast; simp; ring

theorem clipped (w : List Digit) : c.clip (w.foldl c.next c.init) = min 8 (read id w) := by
  induction w using List.reverseRecOn with
  | nil => exact c.startClip
  | append_singleton w a ih =>
    simp [c.updateClip,ih]
    omega

theorem padded (w : List Digit) :
    weight c.trans c.accept c.root (0::0::w) =
      (c.slope : ℤ)*read id w + c.adjusted (w.foldl c.next c.init) [] := by
  rw [← c.adj_eval]
  have h := mass_step c.trans c.accept [c.root] 0 (0::w)
  have hh := mass_step c.trans c.accept (children c.trans [c.root] 0) 0 w
  rw [mass_perm _ _ c.pad] at hh
  have b := mass_blocks c.trans c.accept _ _ c.absorbedYes c.absorbedNo c.acceptYes c.acceptNo
    (c.active c.init) w 0 c.initialZeros
  simpa [adjusted,c.startBias] using (h.trans hh).trans (by simpa using b)

end Census
end ConjRes.Reflection

