import ConjRes.Reflection.Reduced
import ConjRes.Reflection.Forward
import ConjRes.Reflection.Backward

namespace ConjRes.Reflection.Joint

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def stepRow (q : Fin 82) : ℕ :=
  (if q.val < 41 then (if q.val < 20 then (if q.val < 10 then (if q.val < 5 then (if q.val < 2 then (if q.val < 1 then 0x70c141040608080 else 0x204201080408102) else (if q.val < 3 then 0x204081020408102 else (if q.val < 4 then 0x11203c70d182c509 else 0x20450113240810e))) else (if q.val < 7 then (if q.val < 6 then 0x1d386cd19305cb15 else 0x81c7c11e3408102) else (if q.val < 8 then 0x204201020408102 else (if q.val < 9 then 0x204081020408102 else 0x1d386d2234484520)))) else (if q.val < 15 then (if q.val < 12 then (if q.val < 11 then 0x2548912244891224 else 0x24e993a64a992a4) else (if q.val < 13 then 0x2a54614a84484520 else (if q.val < 14 then 0x24eb53ac56992a4 else 0x204081020408127))) else (if q.val < 17 then (if q.val < 16 then 0x34666193130c17ae else 0x1124081026e09b35) else (if q.val < 18 then 0x3972e1c112448102 else (if q.val < 19 then 0x1124081020408102 else 0x204501132408102))))) else (if q.val < 30 then (if q.val < 25 then (if q.val < 22 then (if q.val < 21 then 0x2045c117725dc11 else 0x3f7cf5f3d7af1dba) else (if q.val < 23 then 0x3972e5cb97ee4b40 else (if q.val < 24 then 0x2045c117725dcb9 else 0x2a546152a30aa141))) else (if q.val < 27 then (if q.val < 26 then 0x25911cd468a5e243 else 0x254a94d1a3408102) else (if q.val < 28 then 0x1d386e447311e141 else (if q.val < 29 then 0x2448912a54a952c8 else 0x2548912a54a952a5)))) else (if q.val < 35 then (if q.val < 32 then (if q.val < 31 then 0x24e9811e3408102 else 0x24e993a64a992a5) else (if q.val < 33 then 0x1d386d2234484520 else (if q.val < 34 then 0x254a952a54a952a4 else 0x2a54614a84484520))) else (if q.val < 38 then (if q.val < 36 then 0x25911d2c956952a4 else 0x254a952a54a952a5) else (if q.val < 39 then 0x24e993a64a992a5 else (if q.val < 40 then 0x204081020408127 else 0x2a54a95ab56952a4)))))) else (if q.val < 61 then (if q.val < 51 then (if q.val < 46 then (if q.val < 43 then (if q.val < 42 then 0x2a54a95ab56952a5 else 0x2a54a952a54a952a) else (if q.val < 44 then 0x2a54a95ab56952a5 else (if q.val < 45 then 0x24eb53ac56992a5 else 0x24eb53ad54b552a))) else (if q.val < 48 then (if q.val < 47 then 0x4282f60bd7af5ebd else 0x2a54a952a84a97ae) else (if q.val < 49 then 0x1194b53ad54b552a else (if q.val < 50 then 0x2a54aa5b154c152a else 0x3466aa74d9ae5c4c)))) else (if q.val < 56 then (if q.val < 53 then (if q.val < 52 then 0x3466a99aa54a952a else 0x204081026809a33) else (if q.val < 54 then 0x37a0e27912448127 else (if q.val < 55 then 0x204081026e09b51 else 0x204081026e09bd0))) else (if q.val < 58 then (if q.val < 57 then 0x3972e5cb972e5c11 else 0x3972e5cb972e5cb9) else (if q.val < 59 then 0x3d7af5ebd7af5ebd else (if q.val < 60 then 0x3d7af5ebd7af1dba else 0x3d7af5ebd7af1e3c))))) else (if q.val < 71 then (if q.val < 66 then (if q.val < 63 then (if q.val < 62 then 0x3d7af5ebd7af5ebd else 0x3f7cf5f3d7af5ebd) else (if q.val < 64 then 0x3972e5cb97ee5fbe else (if q.val < 65 then 0x3f7cf5f3d7af1e3c else 0x4282f60bd7af5ebd))) else (if q.val < 68 then (if q.val < 67 then 0x2a54a952a84aa141 else 0x4486aa1aa54a952a) else (if q.val < 69 then 0x3972e5cb988e6243 else (if q.val < 70 then 0x2a54aa6cd8ae6243 else 0x25911cd469a5dcb9)))) else (if q.val < 76 then (if q.val < 73 then (if q.val < 72 then 0x25911e447551d52a else 0x254a952a54a952c8) else (if q.val < 74 then 0x25911d2c956952a5 else (if q.val < 75 then 0x1124081020408127 else 0x2a54aa6cd9ae5c4c))) else (if q.val < 79 then (if q.val < 77 then 0x3972e1c112448127 else (if q.val < 78 then 0x2a54aa6cd9ae5cb9 else 0x3466aa74d9ae5cb9)) else (if q.val < 80 then 0x37a0e683972e5c11 else (if q.val < 81 then 0x37a0e683972e5cb9 else 0x37a0e27912448102)))))))

def step (q : Fin 82) (a : INd) : Fin 82 :=
  entry 82 (stepRow q) (pairIdx a) 7


def fst (q : Fin 82) : Fin 36 := entry 36 0x10101230f0322030707070f0e181721201f1e1d1c1b1a19010101010318171615081413080807070707030807070712071108050707100f0e0d010c0b01010101030a030809080706010105040302010100 q.val 8

def snd (q : Fin 82) : Fin 58 := entry 58 0x2b2939292110381137363518212121333234333231302f2e212d2a2c2b2a29282726252416232221201f020202081e1d0b1c08021b1a19021817161514131211100f0e080d0c0b0a09080706050403020100 q.val 8

theorem proj_step : ∀ q a, fst (step q a) = Forward.lastStep (fst q) a ∧ snd (step q a) = Backward.lastStep (snd q) a := by decide

theorem proj_run (w : List INd) :
    fst (w.foldl step 0) = w.foldl Forward.lastStep 0 ∧
    snd (w.foldl step 0) = w.foldl Backward.lastStep 0 := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w a ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ⟨(proj_step _ _).1.trans (by rw [ih.1]),(proj_step _ _).2.trans (by rw [ih.2])⟩

namespace Ord

def proj (q : Fin 82) : Fin 22 := entry 22 0x10101150c0314030606060c0b100f060613100f061211060101010103100f0e0d070606070706060606030706060606060607050606060c0b06010a09010101010308030706070606010105040302010100 q.val 8

theorem proj_trans : ∀ q a, proj (step q a) = trans (proj q) a := by decide

theorem out_spec : ∀ q, accept (proj q) = (!Forward.lastMask (fst q) 0 && !(false && Backward.lastMask (snd q) 0)) := by decide

theorem spec (w : List INd) : accept (w.foldl trans 0) = true ↔
    novel false (read Prod.fst w) (read Prod.snd w) := by
  have h : proj (w.foldl step 0) = w.foldl trans 0 := by
    induction w using List.reverseRecOn with
    | nil => decide
    | append_singleton w a ih => simp [proj_trans,ih]
  rw [← h,out_spec,(proj_run w).1,(proj_run w).2]
  simp [Bool.eq_false_iff,Forward.earlier_spec,Backward.earlier_spec,earlier,novel]
  <;> grind

end Ord

namespace Refl

def proj (q : Fin 82) : Fin 38 := entry 38 0x251b241b0923222109090915090909090920090909201209091f1c1e1d1c1b1a191809090a0a090909090b0a0909090909090a1709090916150914131211100f0e0d0c0b0a090a0909080706050403020100 q.val 8

theorem proj_trans : ∀ q a, proj (step q a) = trans (proj q) a := by decide

theorem out_spec : ∀ q, accept (proj q) = (!Forward.lastMask (fst q) 0 && !(true && Backward.lastMask (snd q) 0)) := by decide

theorem spec (w : List INd) : accept (w.foldl trans 0) = true ↔
    novel true (read Prod.fst w) (read Prod.snd w) := by
  have h : proj (w.foldl step 0) = w.foldl trans 0 := by
    induction w using List.reverseRecOn with
    | nil => decide
    | append_singleton w a ih => simp [proj_trans,ih]
  rw [← h,out_spec,(proj_run w).1,(proj_run w).2]
  simp [Bool.eq_false_iff,Forward.earlier_spec,Backward.earlier_spec,earlier,novel]
  <;> grind

end Refl

end ConjRes.Reflection.Joint
