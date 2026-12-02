import ConjRes.Reflection23.Reduced
import ConjRes.Reflection23.Forward
import ConjRes.Reflection23.Backward

open ConjRes.Reflection

namespace ConjRes.Reflection23

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def stepRow (q : Fin 106) : ℕ :=
  (if q.val < 53 then (if q.val < 26 then (if q.val < 13 then (if q.val < 6 then (if q.val < 3 then (if q.val < 1 then 0x70c141040608080 else (if q.val < 2 then 0x804201080408102 else 0x204081020408102)) else (if q.val < 4 then 0x11203c70d182c509 else (if q.val < 5 then 0x20454114260890e else 0x1e3a70d9a3260b96))) else (if q.val < 9 then (if q.val < 7 then 0x121c890a03e08102 else (if q.val < 8 then 0x204201020408102 else 0x204081020408102)) else (if q.val < 11 then (if q.val < 10 then 0x1e3a714274c95223 else 0x2952a54a952a54a9) else (if q.val < 12 then 0x2d58ad62b52ad529 else 0x3160657ae4c95223)))) else (if q.val < 19 then (if q.val < 16 then (if q.val < 14 then 0x2d58cd6325ead4a9 else (if q.val < 15 then 0x204b412d5ab56ac else 0x3a7265c3732d9ab4)) else (if q.val < 17 then 0x3f7c4812d7ab5e3b else (if q.val < 18 then 0x41830203f7cf8102 else 0x204081020408102))) else (if q.val < 22 then (if q.val < 20 then 0x3f7c081020408102 else (if q.val < 21 then 0x204541147c08102 else 0x20508142830a03f)) else (if q.val < 24 then (if q.val < 23 then 0x488f1a3c68d16243 else 0x41832e0c19106549) else (if q.val < 25 then 0x20508142830a0c1 else 0x3160658b132c66cc))))) else (if q.val < 39 then (if q.val < 32 then (if q.val < 29 then (if q.val < 27 then 0x29a748dd1a10a7ce else (if q.val < 28 then 0x2a54a6a1f3e20102 else 0x1e3a729d2334a6cc)) else (if q.val < 30 then 0x2952a552952a54d3 else (if q.val < 31 then 0x2a52a552a54a952a else 0x2a54aaa54a808102))) else (if q.val < 35 then (if q.val < 33 then 0x2d58ad0a0a808102 else (if q.val < 34 then 0x204b41020408102 else 0x2d58ad62b54ad52a)) else (if q.val < 37 then (if q.val < 36 then 0x1e3a714274c95223 else 0x2952a54a952a54a9) else (if q.val < 38 then 0x2a54a952a52a9529 else 0x3160657ae4c95223)))) else (if q.val < 46 then (if q.val < 42 then (if q.val < 40 then 0x29a74ab555ea94a9 else (if q.val < 41 then 0x2a54a552a54a952a else 0x2a54a952a54a952a)) else (if q.val < 44 then (if q.val < 43 then 0x2a54a952a54a952a else 0x2d58ad62b54ad52a) else (if q.val < 45 then 0x204b412d5ab56ac else 0x204081020408102))) else (if q.val < 49 then (if q.val < 47 then 0x3162c6bd75ea94a9 else (if q.val < 48 then 0x3162c6bd7aea952a else 0x3162c58b162c58b1)) else (if q.val < 51 then (if q.val < 50 then 0x3162c58b162c58b1 else 0x2d58cd632aead52a) else (if q.val < 52 then 0x2d58cd63362cd8b1 else 0x58991a6468d1a346)))))) else (if q.val < 79 then (if q.val < 66 then (if q.val < 59 then (if q.val < 56 then (if q.val < 54 then 0x3162c58b1b0c6cb4 else (if q.val < 55 then 0x11b4cd63362cd8b1 else 0x3162c6db762d98b1)) else (if q.val < 57 then 0x3ac0c6fdebd2eedc else (if q.val < 58 then 0x3ac0c703162c58b1 else 0x204081027409d60))) else (if q.val < 62 then (if q.val < 60 then 0x65c9771e2c3856ac else (if q.val < 61 then 0x20408102ca0b3e6 else 0x20408102ca0b2e4)) else (if q.val < 64 then (if q.val < 63 then 0x3f7c081020408102 else 0x41830203f7cf8102) else (if q.val < 65 then 0x4183060c1830603f else 0x4183060c183060c1)))) else (if q.val < 72 then (if q.val < 69 then (if q.val < 67 then 0x20508142830a0c1 else (if q.val < 68 then 0x468d1a3468d1a346 else 0x468d1a3468da2243)) else (if q.val < 70 then 0x468d1a3468da3468 else (if q.val < 71 then 0x468d1a3468d1a346 else 0x488f1a3c68d1a346))) else (if q.val < 75 then (if q.val < 73 then 0x4183060c19106447 else (if q.val < 74 then 0x488f1a3c68da3468 else 0x4183060c19106549)) else (if q.val < 77 then (if q.val < 76 then 0x4183060c183060c1 else 0x58991a6468d1a346) else (if q.val < 78 then 0x3162c58b1b0c6c4c else 0x4f9cc673162c58b1))))) else (if q.val < 92 then (if q.val < 85 then (if q.val < 82 then (if q.val < 80 then 0x4183060c19f067ce else (if q.val < 81 then 0x3162c74e9a1067ce else 0x29a748dd1d30a0c1)) else (if q.val < 83 then 0x29a74a9d263498b1 else (if q.val < 84 then 0x2a54a552952a54d3 else 0x2a54aaa54a808102))) else (if q.val < 88 then (if q.val < 86 then 0x29a74ab55aea952a else (if q.val < 87 then 0x2a54a552a54a952a else 0x3162c6bd7aea952a)) else (if q.val < 90 then (if q.val < 89 then 0x3162c58b1b0c6c4c else 0x3162c58b1b0c6cb4) else (if q.val < 91 then 0x3f7cb412d5ab56ac else 0x3162c74debd2eedc)))) else (if q.val < 99 then (if q.val < 95 then (if q.val < 93 then 0x418376062c3856ac else (if q.val < 94 then 0x4183060c1830603f else 0x3162c74e9d3060c1)) else (if q.val < 97 then (if q.val < 96 then 0x3ac0c6fe9d3060c1 else 0x3ac0c703162c58b1) else (if q.val < 98 then 0x3f7c081020408102 else 0x41830203f7cf8102))) else (if q.val < 102 then (if q.val < 100 then 0x65c907241830603f else (if q.val < 101 then 0x65c90724183060c1 else 0x20408102ca0b2e4)) else (if q.val < 104 then (if q.val < 103 then 0x65c9031bf7cf8102 else 0x20408102ca0b3e6) else (if q.val < 105 then 0x468d1a3468da3468 else 0x3162c74e9d3060c1)))))))

def step (q : Fin 106) (a : INd) : Fin 106 :=
  entry 106 (stepRow q) (pairIdx a) 7


def fst (q : Fin 106) : Fin 45 := entry 45 0x46c04104104c31baea30aa4aa271c71d11c745071b9a53248e28607de74104104130c29c6da6486172081c71d530a2071c75561d55084c54471d24503cc38d04130c30a2ca209207181045103081040 q.val 6

def snd (q : Fin 106) : Fin 72 := entry 72 0x12c78d156c388c5843869614180454387ef9e8278ecc254a95c374ae9cb86ed9ab466592b262c16af5cb562b54a54272c992a446881020408421407c59e3a201021070d9a3260b962a50992222080f1c2068c16284880e182840608080 q.val 7

theorem run (w : List INd) :
    fst (w.foldl step 0) = w.foldl Forward.lastStep 0 ∧
    snd (w.foldl step 0) = w.foldl Backward.lastStep 0 := by
  have move : ∀ q a, fst (step q a) = Forward.lastStep (fst q) a ∧
      snd (step q a) = Backward.lastStep (snd q) a := by decide
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w a ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ⟨(move _ _).1.trans (by rw [ih.1]), (move _ _).2.trans (by rw [ih.2])⟩

namespace Ord

def proj (q : Fin 106) : Fin 28 := entry 28 0x1db084210a952d6548c20c6318ce319cd9c8c655ed391ab4304210854a44e5181cc639cc631948398c6318c631de5718c6734ca62c21529484a0e6398c10948310420 q.val 5

theorem spec (w : List INd) : accept (w.foldl trans 0) = true ↔
    novel false (read Prod.fst w) (read Prod.snd w) := by
  have move : ∀ q a, proj (step q a) = trans (proj q) a := by decide
  have out : ∀ q, accept (proj q) = (!Forward.seen (fst q) 0 && !(false && Backward.seen (snd q) 0)) := by decide
  have h : proj (w.foldl step 0) = w.foldl trans 0 := by
    induction w using List.reverseRecOn with
    | nil => decide
    | append_singleton w a ih => simp [move,ih]
  rw [← h,out,(run w).1,(run w).2]
  simp [Bool.eq_false_iff,Forward.earlier_spec,earlier,novel]

end Ord

namespace Refl

def proj (q : Fin 106) : Fin 48 := entry 48 0x266bee79db4e3dd749b2baa92492492682495492492492679892499642542638a17a07de75c6da24928a24924920b28924924924924a6585c92495952544d24503c838d30b2892892481c61440c2040 q.val 6

theorem spec (w : List INd) : accept (w.foldl trans 0) = true ↔
    novel true (read Prod.fst w) (read Prod.snd w) := by
  have move : ∀ q a, proj (step q a) = trans (proj q) a := by decide
  have out : ∀ q, accept (proj q) = (!Forward.seen (fst q) 0 && !(true && Backward.seen (snd q) 0)) := by decide
  have h : proj (w.foldl step 0) = w.foldl trans 0 := by
    induction w using List.reverseRecOn with
    | nil => decide
    | append_singleton w a ih => simp [move,ih]
  rw [← h,out,(run w).1,(run w).2]
  simp [Bool.eq_false_iff,Forward.earlier_spec,Backward.earlier_spec,earlier,novel]
  grind

end Refl

end ConjRes.Reflection23
