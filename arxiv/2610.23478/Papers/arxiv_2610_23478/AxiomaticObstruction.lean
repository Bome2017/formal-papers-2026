module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2610_23478.AxiomaticRank

import Papers.arxiv_2610_23478.W1Basis

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Uniform Axiomatic Obstruction, Finite Countermodels, and Infinite Rank (`§3.4–§3.5`)

Formalizes Sections 3.4–3.5 of `arXiv:2610.23478`:

1. Absorption normal form (`ind:lem:normal`) and polynomial context linearization
   (`ind:lem:contexts`), refining Mal'cev steps of `localGenRel` into chains of single-monomial
   absorption steps preserving `kernelCongruence`.
2. Proper-support old-factor realization (`ind:lem:realization`), the uniform sparse absorption
   bound (`ind:lem:sparse`), and the uniform variable-count obstruction (`ind:thm:bound`) barring
   elementary congruence crossings between `F_m` and `F_m + λ_{Z_m}` when `2m + 2 > max(4k, 16)`.
3. Finite countermodels `counterModel k = D_{k, Z_{max(2k, 8)}}` (`ind:thm:finite`), infinite
   axiomatic rank and nonfinite basability throughout `[W_2, W_∞]` (`ind:thm:main`), consequences
   for `W_n` and adjacent intervals `[W_n, W_{n+1}]` and `[W_1, W_2]` (`cor:individual-rank`,
   `cor:adjacent-all-NFB`), and identity-variable complexity bounds (`ind:cor:complexity`).
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Absorption Normal Form (`ind:lem:normal`) -/

section AbsorptionNormalForm

private lemma derives_addTerm_finsetSum_of_forall {α : Type*}
    (p : addIdempSemiring.Term α) {qSet : Finset (FreeSemigroup α)} (hq : qSet.Nonempty)
    (h : ∀ v ∈ qSet, Derives (aiAxioms : Set addIdempSemiring.FinEquation)
      p (addTerm p v.toTerm)) :
    Derives (aiAxioms : Set addIdempSemiring.FinEquation)
      p (addTerm p (finsetToTerm qSet hq)) := by
  classical induction qSet using Finset.induction with
  | empty => cases hq with | intro _ hm => exact (Finset.notMem_empty _ hm).elim
  | @insert v S _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · refine (h v (Finset.mem_singleton_self v)).trans (derives_aiAxioms_of_wordSupport_eq ?_)
      simp [Term.wordSupport_addTerm, Term.wordSupport_toTerm, wordSupport_finsetToTerm]
    · have h1 := ih hSne fun u hu ↦ h u (Finset.mem_insert_of_mem hu)
      have h2 := h v (Finset.mem_insert_self v S)
      refine h1.trans ((derives_addTerm h2 (Derives.refl _)).trans
        (derives_aiAxioms_of_wordSupport_eq ?_))
      ext w
      simp [Term.wordSupport_addTerm, Term.wordSupport_toTerm, wordSupport_finsetToTerm]

/-- **Proposition `ind:lem:normal` (Syntactic absorption normal form)**: modulo `aiAxioms`,
`p ≈ q` holds iff `p` absorbs every monomial of `q` and `q` absorbs every monomial of `p`. -/
theorem absorptionNormalForm_derives_iff {α : Type*} [DecidableEq α]
    {p q : addIdempSemiring.Term α} :
    Derives (aiAxioms : Set addIdempSemiring.FinEquation) p q ↔
      (∀ v ∈ q.wordSupport,
        Derives (aiAxioms : Set addIdempSemiring.FinEquation) p (addTerm p v.toTerm)) ∧
      (∀ u ∈ p.wordSupport,
        Derives (aiAxioms : Set addIdempSemiring.FinEquation) q (addTerm q u.toTerm)) := by
  constructor
  · intro hpq
    refine ⟨fun v hv ↦ ?_, fun u hu ↦ ?_⟩
    · have hq : Derives (aiAxioms : Set addIdempSemiring.FinEquation)
          q (addTerm q v.toTerm) := derives_aiAxioms_of_wordSupport_eq (by
        simp [Term.wordSupport_addTerm, Term.wordSupport_toTerm,
          Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hv)])
      exact hpq.trans (hq.trans (derives_addTerm hpq.symm (Derives.refl _)))
    · have hp : Derives (aiAxioms : Set addIdempSemiring.FinEquation)
          p (addTerm p u.toTerm) := derives_aiAxioms_of_wordSupport_eq (by
        simp [Term.wordSupport_addTerm, Term.wordSupport_toTerm,
          Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hu)])
      exact hpq.symm.trans (hp.trans (derives_addTerm hpq (Derives.refl _)))
  · rintro ⟨hp, hq⟩
    have hp1 : Derives (aiAxioms : Set addIdempSemiring.FinEquation) p (addTerm p q) :=
      (derives_addTerm_finsetSum_of_forall p q.wordSupport_nonempty hp).trans
        (derives_aiAxioms_of_wordSupport_eq (by simp [Term.wordSupport_addTerm,
          wordSupport_finsetToTerm]))
    have hq1 : Derives (aiAxioms : Set addIdempSemiring.FinEquation) q (addTerm q p) :=
      (derives_addTerm_finsetSum_of_forall q p.wordSupport_nonempty hq).trans
        (derives_aiAxioms_of_wordSupport_eq (by simp [Term.wordSupport_addTerm,
          wordSupport_finsetToTerm]))
    have hcomm : Derives (aiAxioms : Set addIdempSemiring.FinEquation)
        (addTerm p q) (addTerm q p) :=
      derives_aiAxioms_of_wordSupport_eq (by simp [Term.wordSupport_addTerm, Finset.union_comm])
    exact hp1.trans (hcomm.trans hq1.symm)

/-- **Proposition `ind:lem:normal` (Semantic absorption normal form)**: in any compatible
`AddIdempSemiring`, `p ≈ q` holds iff `p ≈ p + v` for every `v ∈ q.wordSupport` and
`q ≈ q + u` for every `u ∈ p.wordSupport`. -/
theorem absorptionNormalForm_satisfies_iff {S α : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] [DecidableEq α]
    (p q : addIdempSemiring.Term α) :
    SatisfiesEquation S p q ↔
      (∀ v ∈ q.wordSupport, SatisfiesEquation S p (addTerm p v.toTerm)) ∧
      (∀ u ∈ p.wordSupport, SatisfiesEquation S q (addTerm q u.toTerm)) := by
  rw [satisfiesEquation_iff_forall_wordSupport_absorb, and_comm]
  refine and_congr (forall₂_congr fun u _ ↦ ?_) (forall₂_congr fun v _ ↦ ?_) <;>
    simp only [satisfiesEquation_iff, realize_addTerm, add_comm, eq_comm]

theorem varFinset_addTerm_toTerm_subset_of_mem_wordSupport {α : Type*} [DecidableEq α]
    {p q : addIdempSemiring.Term α} {v : FreeSemigroup α} (hv : v ∈ q.wordSupport) :
    (addTerm p v.toTerm).varFinset ⊆ p.varFinset ∪ q.varFinset := by
  rw [varFinset_addTerm, FreeSemigroup.varFinset_toTerm, Term.varFinset_eq_biUnion_vars q]
  exact Finset.union_subset_union_right (Finset.subset_biUnion_of_mem FreeSemigroup.vars hv)

end AbsorptionNormalForm

/-! ### Context Linearization and Monomial-Absorption Refinement (`ind:lem:contexts`) -/

section ContextLinearization

/-- Optional left additive summand `E + y` (`E = none` omits the summand without a `0`). -/
def optAdd {M : Type*} [Add M] : Option M → M → M | none, y => y | some e, y => e + y
/-- Optional left/right multipliers `M * z * N` (`none` omits the corresponding factor). -/
def optMul {M : Type*} [Mul M] : Option M → M → Option M → M
  | none, z, none => z | some l, z, none => l * z
  | none, z, some r => z * r | some l, z, some r => l * z * r
/-- Combine two optional additive summands. -/
def optAddMerge {M : Type*} [Add M] : Option M → Option M → Option M
  | none, y => y | x, none => x | some x, some y => some (x + y)
/-- Combine two optional multiplicative factors. -/
def optMulMerge {M : Type*} [Mul M] : Option M → Option M → Option M
  | none, y => y | x, none => x | some x, some y => some (x * y)
/-- Multiply an optional term `E` on both sides by optional factors `(L, R)`. -/
def optMulOpt {M : Type*} [Mul M] : Option M → Option M → Option M → Option M
  | _, none, _ => none | l, some e, r => some (optMul l e r)

@[simp] theorem optAdd_none {M : Type*} [Add M] (y : M) : optAdd none y = y := rfl
@[simp] theorem optAdd_some {M : Type*} [Add M] (e y : M) : optAdd (some e) y = e + y := rfl
@[simp] theorem optMul_none_none {M : Type*} [Mul M] (z : M) : optMul none z none = z := rfl
@[simp] theorem optMul_some_none {M : Type*} [Mul M] (l z : M) :
    optMul (some l) z none = l * z := rfl
@[simp] theorem optMul_none_some {M : Type*} [Mul M] (z r : M) :
    optMul none z (some r) = z * r := rfl
@[simp] theorem optMul_some_some {M : Type*} [Mul M] (l z r : M) :
    optMul (some l) z (some r) = l * z * r := rfl

theorem optAdd_optAdd {M : Type*} [AddSemigroup M] (e₁ e₂ : Option M) (y : M) :
    optAdd e₁ (optAdd e₂ y) = optAdd (optAddMerge e₁ e₂) y := by
  cases e₁ <;> cases e₂ <;> simp [optAddMerge, add_assoc]

@[simp] theorem optMulMerge_none_right {M : Type*} [Mul M] (x : Option M) :
    optMulMerge x none = x := by cases x <;> rfl

theorem optAdd_add_right {M : Type*} [AddCommSemigroup M] (e : Option M) (y c : M) :
    optAdd e y + c = optAdd (optAddMerge e (some c)) y := by
  cases e with | none => exact add_comm y c | some a => dsimp [optAdd, optAddMerge]; ac_rfl

theorem optMul_add {M : Type*} [Distrib M]
    (l : Option M) (a b : M) (r : Option M) :
    optMul l (a + b) r = optMul l a r + optMul l b r := by
  cases l <;> cases r <;> simp [left_distrib, right_distrib]

theorem optMul_optAdd {M : Type*} [Distrib M]
    (l e : Option M) (y : M) (r : Option M) :
    optMul l (optAdd e y) r = optAdd (optMulOpt l e r) (optMul l y r) := by
  cases e with | none => rfl | some _ => simp [optMulOpt, optMul_add]

theorem optMul_optMul {M : Type*} [Semigroup M]
    (l₁ l₂ : Option M) (z : M) (r₂ r₁ : Option M) :
    optMul l₁ (optMul l₂ z r₂) r₁ = optMul (optMulMerge l₁ l₂) z (optMulMerge r₂ r₁) := by
  cases l₁ <;> cases l₂ <;> cases r₂ <;> cases r₁ <;> simp [optMulMerge, mul_assoc]

theorem optAdd_linear_comp {M : Type*} [AddIdempSemiring M]
    (E₁ L₁ R₁ E₂ L₂ R₂ : Option M) (z : M) :
    optAdd E₁ (optMul L₁ (optAdd E₂ (optMul L₂ z R₂)) R₁) =
      optAdd (optAddMerge E₁ (optMulOpt L₁ E₂ R₁))
        (optMul (optMulMerge L₁ L₂) z (optMulMerge R₂ R₁)) := by
  rw [optMul_optAdd, optAdd_optAdd, optMul_optMul]

theorem optAdd_natLE {M : Type*} [AddIdempSemiring M] (E : Option M) {a b : M}
    (h : natLE a b) : natLE (optAdd E a) (optAdd E b) := by
  cases E with | none => exact h | some e => exact add_natLE_add (natLE_refl e) h

theorem optMul_natLE {M : Type*} [AddIdempSemiring M] (L : Option M) {a b : M}
    (h : natLE a b) (R : Option M) : natLE (optMul L a R) (optMul L b R) := by
  cases L <;> cases R
  · exact h
  · exact mul_natLE_mul_right h _
  · exact mul_natLE_mul_left _ h
  · exact mul_natLE_mul_right (mul_natLE_mul_left _ h) _

theorem natLE_optAdd_right {M : Type*} [AddIdempSemiring M] (E : Option M) (y : M) :
    natLE y (optAdd E y) := by
  cases E with | none => exact natLE_refl y | some e => exact natLE_add_right e y

theorem optAdd_le_mem_iff {X : Type*} [DecidableEq X] (E : Option (PowerQuot X))
    (U V : PowerQuot X) (hsub : U.toFinset ⊆ V.toFinset) :
    (optAdd E U).toFinset ⊆ (optAdd E V).toFinset :=
  PowerQuot.natLE_iff_subset.mp (optAdd_natLE E (PowerQuot.natLE_iff_subset.mpr hsub))

theorem optMul_le_mem_iff {X : Type*} [DecidableEq X] (L : Option (PowerQuot X))
    (U V : PowerQuot X) (R : Option (PowerQuot X)) (hsub : U.toFinset ⊆ V.toFinset) :
    (optMul L U R).toFinset ⊆ (optMul L V R).toFinset :=
  PowerQuot.natLE_iff_subset.mp (optMul_natLE L (PowerQuot.natLE_iff_subset.mpr hsub) R)

/-- Single-hole polynomial context in signature `(+, *)` over `M`. -/
inductive SingleHoleContext (M : Type*) : Type _
  /-- The hole `z` itself. -/ | hole : SingleHoleContext M
  /-- Left addition `c + [·]`. -/ | addLeft (c : M) (ctx : SingleHoleContext M)
  /-- Right addition `[·] + c`. -/ | addRight (ctx : SingleHoleContext M) (c : M)
  /-- Left multiplication `c * [·]`. -/ | mulLeft (c : M) (ctx : SingleHoleContext M)
  /-- Right multiplication `[·] * c`. -/ | mulRight (ctx : SingleHoleContext M) (c : M)

namespace SingleHoleContext

/-- Evaluate a single-hole polynomial context at `z : M`. -/
def eval {M : Type*} [Add M] [Mul M] : SingleHoleContext M → M → M
  | .hole, z => z
  | .addLeft c ctx, z => c + ctx.eval z | .addRight ctx c, z => ctx.eval z + c
  | .mulLeft c ctx, z => c * ctx.eval z | .mulRight ctx c, z => ctx.eval z * c

@[simp] theorem eval_hole {M : Type*} [Add M] [Mul M] (z : M) :
    (hole : SingleHoleContext M).eval z = z := rfl
@[simp] theorem eval_addLeft {M : Type*} [Add M] [Mul M] (c : M) (ctx : SingleHoleContext M)
    (z : M) : (addLeft c ctx).eval z = c + ctx.eval z := rfl
@[simp] theorem eval_addRight {M : Type*} [Add M] [Mul M] (ctx : SingleHoleContext M) (c : M)
    (z : M) : (addRight ctx c).eval z = ctx.eval z + c := rfl
@[simp] theorem eval_mulLeft {M : Type*} [Add M] [Mul M] (c : M) (ctx : SingleHoleContext M)
    (z : M) : (mulLeft c ctx).eval z = c * ctx.eval z := rfl
@[simp] theorem eval_mulRight {M : Type*} [Add M] [Mul M] (ctx : SingleHoleContext M) (c : M)
    (z : M) : (mulRight ctx c).eval z = ctx.eval z * c := rfl

/-- **Lemma `ind:lem:contexts` (Linearization of polynomial contexts)**: every single-hole
polynomial context over an `AddIdempSemiring` has the schematic form `E + M * z * N`. -/
theorem exists_linearForm {M : Type*} [AddIdempSemiring M] (ctx : SingleHoleContext M) :
    ∃ E L R : Option M, ∀ z : M, ctx.eval z = optAdd E (optMul L z R) := by
  induction ctx with
  | hole => exact ⟨none, none, none, fun _ ↦ rfl⟩
  | addLeft c _ ih =>
    rcases ih with ⟨E, L, R, h⟩
    exact ⟨optAddMerge (some c) E, L, R, fun z ↦ by
      rw [eval_addLeft, h z, ← optAdd_some c, optAdd_optAdd]⟩
  | addRight _ c ih =>
    rcases ih with ⟨E, L, R, h⟩
    exact ⟨optAddMerge E (some c), L, R, fun z ↦ by
      rw [eval_addRight, h z, optAdd_add_right]⟩
  | mulLeft c _ ih =>
    rcases ih with ⟨E, L, R, h⟩
    exact ⟨optMulOpt (some c) E none, optMulMerge (some c) L, R, fun z ↦ by
      rw [eval_mulLeft, h z, ← optMul_some_none c, optMul_optAdd, optMul_optMul]; simp⟩
  | mulRight _ c ih =>
    rcases ih with ⟨E, L, R, h⟩
    exact ⟨optMulOpt none E (some c), L, optMulMerge R (some c), fun z ↦ by
      rw [eval_mulRight, h z, ← optMul_none_some _ c, optMul_optAdd, optMul_optMul]; rfl⟩

end SingleHoleContext

/-- Directed single-monomial absorption step in linearized context `(E, M, N)` using a
`≤ k`-variable absorption identity `p ≈ p + w` valid in `HatMirrorWordSemiring 2`. -/
def DirMonoAbsorbStep (k : ℕ) (X : Type*) [DecidableEq X] (A B : PowerQuot X) : Prop :=
  ∃ (E M N : Option (PowerQuot X)) (r : ℕ) (p : addIdempSemiring.Term (Fin r))
    (w : FreeSemigroup (Fin r)) (β : Fin r → PowerQuot X),
    r ≤ k ∧
    SatisfiesEquation (HatMirrorWordSemiring 2) p (addTerm p w.toTerm) ∧
    A = optAdd E (optMul M (p.realize β) N) ∧
    B = optAdd E (optMul M ((addTerm p w.toTerm).realize β) N)

/-- Symmetric single-monomial absorption step in linearized context `(E, M, N)`. -/
def MonoAbsorbStep (k : ℕ) (X : Type*) [DecidableEq X] (U V : PowerQuot X) : Prop :=
  DirMonoAbsorbStep k X U V ∨ DirMonoAbsorbStep k X V U

theorem MonoAbsorbStep.symm {k : ℕ} {X : Type*} [DecidableEq X] {U V : PowerQuot X}
    (h : MonoAbsorbStep k X U V) : MonoAbsorbStep k X V U := h.elim Or.inr Or.inl

theorem DirMonoAbsorbStep.map_linear {k : ℕ} {X : Type*} [DecidableEq X]
    {A B : PowerQuot X} (h : DirMonoAbsorbStep k X A B) (E₀ M₀ N₀ : Option (PowerQuot X)) :
    DirMonoAbsorbStep k X (optAdd E₀ (optMul M₀ A N₀)) (optAdd E₀ (optMul M₀ B N₀)) := by
  rcases h with ⟨E, M, N, r, p, w, β, hr, hsat, rfl, rfl⟩
  exact ⟨optAddMerge E₀ (optMulOpt M₀ E N₀), optMulMerge M₀ M, optMulMerge N N₀,
    r, p, w, β, hr, hsat,
    optAdd_linear_comp E₀ M₀ N₀ E M N (p.realize β),
    optAdd_linear_comp E₀ M₀ N₀ E M N ((addTerm p w.toTerm).realize β)⟩

theorem MonoAbsorbStep.map_singleHoleContext {k : ℕ} {X : Type*} [DecidableEq X]
    {U V : PowerQuot X} (h : MonoAbsorbStep k X U V) (ctx : SingleHoleContext (PowerQuot X)) :
    MonoAbsorbStep k X (ctx.eval U) (ctx.eval V) := by
  obtain ⟨E, M, N, hlin⟩ := ctx.exists_linearForm
  rw [hlin U, hlin V]
  exact h.elim (fun d ↦ Or.inl (d.map_linear E M N)) (fun d ↦ Or.inr (d.map_linear E M N))

private lemma reflTransGen_monoAbsorb_ctx {k : ℕ} {X : Type*} [DecidableEq X]
    {U V : PowerQuot X} (h : Relation.ReflTransGen (MonoAbsorbStep k X) U V)
    (ctx : SingleHoleContext (PowerQuot X)) :
    Relation.ReflTransGen (MonoAbsorbStep k X) (ctx.eval U) (ctx.eval V) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hs.map_singleHoleContext ctx)

private lemma reflTransGen_monoAbsorb_unaryPolyOp {k : ℕ} {X : Type*} [DecidableEq X]
    {q : PowerQuot X → PowerQuot X} (hq : IsUnaryPolyOp addIdempSemiring q)
    {U V : PowerQuot X} (h : Relation.ReflTransGen (MonoAbsorbStep k X) U V) :
    Relation.ReflTransGen (MonoAbsorbStep k X) (q U) (q V) := by
  induction hq with
  | id => exact h
  | const c => exact .refl
  | @funMap n f g _ ih =>
    cases f with
    | add =>
      simpa only [CompatibleAddIdempSemiring.funMap_add, SingleHoleContext.eval] using
        (reflTransGen_monoAbsorb_ctx (ih 0) (.addRight .hole (g 1 U))).trans
          (reflTransGen_monoAbsorb_ctx (ih 1) (.addLeft (g 0 V) .hole))
    | mul =>
      simpa only [CompatibleAddIdempSemiring.funMap_mul, SingleHoleContext.eval] using
        (reflTransGen_monoAbsorb_ctx (ih 0) (.mulRight .hole (g 1 U))).trans
          (reflTransGen_monoAbsorb_ctx (ih 1) (.mulLeft (g 0 V) .hole))

private lemma reflTransGen_dirMonoAbsorb_finsetSum {k r : ℕ} {X : Type*} [DecidableEq X]
    (hr : r ≤ k) (p : addIdempSemiring.Term (Fin r)) (β : Fin r → PowerQuot X)
    {S : Finset (FreeSemigroup (Fin r))} (hS : S.Nonempty)
    (hsat : ∀ v ∈ S, SatisfiesEquation (HatMirrorWordSemiring 2) p (addTerm p v.toTerm)) :
    Relation.ReflTransGen (DirMonoAbsorbStep k X)
      (p.realize β) (p.realize β + finsetSum S hS (FreeSemigroup.lift β)) := by
  classical induction S using Finset.induction with
  | empty => cases hS with | intro _ h => exact (Finset.notMem_empty _ h).elim
  | @insert v S _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · refine Relation.ReflTransGen.single
        ⟨none, none, none, r, p, v, β, hr, hsat v (Finset.mem_singleton_self v), rfl, ?_⟩
      simp [realize_addTerm]
    · have hih := ih hSne fun u hu ↦ hsat u (Finset.mem_insert_of_mem hu)
      refine hih.tail ⟨some (finsetSum S hSne (FreeSemigroup.lift β)), none, none,
        r, p, v, β, hr, hsat v (Finset.mem_insert_self v S), ?_, ?_⟩
      · simp [add_comm]
      · simp [realize_addTerm, finsetSum_insert hSne]; ac_rfl

private lemma reflTransGen_monoAbsorb_symm {k : ℕ} {X : Type*} [DecidableEq X]
    {U V : PowerQuot X} (h : Relation.ReflTransGen (MonoAbsorbStep k X) U V) :
    Relation.ReflTransGen (MonoAbsorbStep k X) V U := by
  induction h with | refl => exact .refl | tail _ hs ih => exact .head hs.symm ih

private lemma reflTransGen_dir_to_symm {k : ℕ} {X : Type*} [DecidableEq X]
    {U V : PowerQuot X} (h : Relation.ReflTransGen (DirMonoAbsorbStep k X) U V) :
    Relation.ReflTransGen (MonoAbsorbStep k X) U V := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (Or.inl hs)

private lemma reflTransGen_monoAbsorb_of_localGenRel {k : ℕ} {X : Type*} [DecidableEq X]
    {x y : PowerQuot X} (h : localGenRel k X x y) :
    Relation.ReflTransGen (MonoAbsorbStep k X) x y := by
  rcases h with ⟨⟨r, p, q⟩, ⟨hpq, hr⟩, β, rfl, rfl⟩
  dsimp only at hpq hr ⊢
  rw [mem_finEqTheory_iff, absorptionNormalForm_satisfies_iff] at hpq
  have h1 := reflTransGen_dir_to_symm
    (reflTransGen_dirMonoAbsorb_finsetSum hr p β q.wordSupport_nonempty hpq.1)
  have h2 := reflTransGen_dir_to_symm
    (reflTransGen_dirMonoAbsorb_finsetSum hr q β p.wordSupport_nonempty hpq.2)
  have h2_symm := reflTransGen_monoAbsorb_symm h2
  rw [← realize_eq_finsetSum_wordSupport q β] at h1
  rw [← realize_eq_finsetSum_wordSupport p β, add_comm] at h2_symm
  exact h1.trans h2_symm

/-- **Lemma `ind:lem:contexts` (Refinement of Mal'cev steps)**: every elementary Mal'cev
polynomial step of `localGenRel k X` refines to a finite chain of linearized single-monomial
absorption steps `MonoAbsorbStep k X`. -/
theorem malcevStep_localGenRel_to_monoAbsorb {k : ℕ} {X : Type*} [DecidableEq X]
    {U V : PowerQuot X} (h : Congruence.MalcevStep addIdempSemiring (localGenRel k X) U V) :
    Relation.ReflTransGen (MonoAbsorbStep k X) U V := by
  rcases h with ⟨q, x, y, hq, hxy | hyx, rfl, rfl⟩
  · exact reflTransGen_monoAbsorb_unaryPolyOp hq (reflTransGen_monoAbsorb_of_localGenRel hxy)
  · exact reflTransGen_monoAbsorb_symm
      (reflTransGen_monoAbsorb_unaryPolyOp hq (reflTransGen_monoAbsorb_of_localGenRel hyx))

theorem kernelCongruence_of_monoAbsorbStep {k m : ℕ} {U V : PowerQuot (ZVar m)}
    (h : MonoAbsorbStep k (ZVar m) U V) : kernelCongruence m U V := by
  have hdir : ∀ {A B : PowerQuot (ZVar m)},
      DirMonoAbsorbStep k (ZVar m) A B → kernelCongruence m A B := by
    rintro _ _ ⟨E, M, N, r, p, w, β, _, hsat, rfl, rfl⟩ α
    have hpw : evalExtensionHom α (p.realize β) =
        evalExtensionHom α ((addTerm p w.toTerm).realize β) := by
      rw [← HomClass.realize_term (evalExtensionHom α),
        ← HomClass.realize_term (evalExtensionHom α)]
      exact hsat (evalExtensionHom α ∘ β)
    have hmul : ∀ (L : Option (PowerQuot (ZVar m))) (a b : PowerQuot (ZVar m))
        (R : Option (PowerQuot (ZVar m))), evalExtensionHom α a = evalExtensionHom α b →
        evalExtensionHom α (optMul L a R) = evalExtensionHom α (optMul L b R) := by
      intro L a b R hab; cases L <;> cases R <;> simp [hab]
    cases E with
    | none => exact hmul M _ _ N hpw
    | some e =>
      simp only [optAdd_some, evalExtensionHom_add]
      exact congrArg (evalExtensionHom α e + ·) (hmul M _ _ N hpw)
  exact h.elim (fun d ↦ hdir d) (fun d ↦ (kernelCongruence m).symm (hdir d))

theorem dirMonoAbsorbStep_subset {k : ℕ} {X : Type*} [DecidableEq X]
    {A B : PowerQuot X} (h : DirMonoAbsorbStep k X A B) : A.toFinset ⊆ B.toFinset := by
  rcases h with ⟨E, M, N, r, p, w, β, _, _, rfl, rfl⟩
  exact optAdd_le_mem_iff E _ _ (optMul_le_mem_iff M _ _ N (by
    rw [realize_addTerm]; exact PowerQuot.natLE_iff_subset.mp (natLE_add_left _ _)))

theorem dirMonoAbsorbStep_of_crossing {k m : ℕ} (hm : 1 ≤ m)
    {U V : PowerQuot (ZVar m)} (hU : U ∈ fiberShortSet m hm) (hV : V ∈ fiberLongSet m hm)
    (h : MonoAbsorbStep k (ZVar m) U V) : DirMonoAbsorbStep k (ZVar m) U V :=
  h.elim id fun hVU ↦ False.elim (lambdaFull_notMem_of_mem_fiberShortSet hU
    (dirMonoAbsorbStep_subset hVU (lambdaFull_mem_of_mem_fiberLongSet hV)))

end ContextLinearization

/-! ### Realization (`ind:lem:realization`) and Sparse Bound (`ind:lem:sparse`) -/

section RealizationAndSparseBound

/-- **Lemma `ind:lem:realization` (Common old-factor realization on a proper support)**: if
`S ⊂ Z_m` with `a ∈ S`, then there is `α : Z_m → Â_2` mapping every `v ∈ S_m` with `c(v) ⊆ S`
to `abba`. -/
theorem exists_eval_sSet_eq_word2abba {m : ℕ} (hm : 1 ≤ m) {S : Finset (ZVar m)}
    (hS : S ⊂ Finset.univ) (ha : ZVar.a ∈ S) :
    ∃ α : ZVar m → HatMirrorWordSemiring 2,
      ∀ v ∈ sSet m hm, v.vars ⊆ S → FreeSemigroup.lift α v = word2abba := by
  obtain ⟨x, _, hxS⟩ := (Finset.ssubset_iff_of_subset (Finset.subset_univ S)).mp hS
  have hxa : x ≠ .a := fun h ↦ hxS (h ▸ ha)
  refine ⟨thetaDel x, fun v hv hvS ↦ ?_⟩
  have hxv : x ∉ v.vars := fun h ↦ hxS (hvS h)
  rw [deletion_lift_mem_sSet hm hxa hv, ite_eq_right_iff.mpr fun h ↦ (hxv h).elim]

/-- Lift an optional short word to an optional singleton in `PowerQuot X`. -/
def optWordToPower {X : Type*} [DecidableEq X] :
    Option (FreeSemigroup X) → Option (PowerQuot X)
  | none => none | some w => some (PowerQuot.singleWord w)

/-- Length of an optional word (`0` when formally omitted). -/
def optWordLen {X : Type*} : Option (FreeSemigroup X) → ℕ
  | none => 0 | some w => w.length

/-- Variable support of an optional word (`∅` when formally omitted). -/
def optWordVars {X : Type*} [DecidableEq X] : Option (FreeSemigroup X) → Finset X
  | none => ∅ | some w => w.vars

/-- Multiply an element `u : PQuot X` by optional word factors on both sides. -/
def optPQuotMul {X : Type*} [DecidableEq X]
    (s_opt : Option (FreeSemigroup X)) (u : PQuot X) (t_opt : Option (FreeSemigroup X)) :
    PQuot X :=
  optMul (s_opt.map PQuot.ofWord) u (t_opt.map PQuot.ofWord)

theorem mem_optWordToPower_mul_iff {X : Type*} [DecidableEq X]
    (s_opt : Option (FreeSemigroup X)) (U : PowerQuot X) (t_opt : Option (FreeSemigroup X))
    (q : PQuot X) :
    q ∈ optMul (optWordToPower s_opt) U (optWordToPower t_opt) ↔
      ∃ u ∈ U, optPQuotMul s_opt u t_opt = q := by
  cases s_opt with
  | none =>
    cases t_opt with
    | none => simp [optWordToPower, optPQuotMul]
    | some t =>
      simp only [optWordToPower, optMul_none_some, PowerQuot.mem_mul, PowerQuot.mem_singleWord,
        optPQuotMul, Option.map_some]
      exact ⟨fun ⟨u, hu, b, hb, eq⟩ ↦ ⟨u, hu, by simpa [hb] using eq⟩,
        fun ⟨u, hu, eq⟩ ↦ ⟨u, hu, PQuot.ofWord t, rfl, eq⟩⟩
  | some s =>
    cases t_opt with
    | none =>
      simp only [optWordToPower, optMul_some_none, PowerQuot.mem_mul, PowerQuot.mem_singleWord,
        optPQuotMul, Option.map_some]
      exact ⟨fun ⟨a, ha, u, hu, eq⟩ ↦ ⟨u, hu, by simpa [ha] using eq⟩,
        fun ⟨u, hu, eq⟩ ↦ ⟨PQuot.ofWord s, rfl, u, hu, eq⟩⟩
    | some t =>
      simp only [optWordToPower, optMul_some_some, PowerQuot.mem_mul, PowerQuot.mem_singleWord,
        optPQuotMul, Option.map_some]
      exact ⟨fun ⟨_, ⟨a, ha, u, hu, rfl⟩, b, hb, eq⟩ ↦ ⟨u, hu, by simpa [ha, hb] using eq⟩,
        fun ⟨u, hu, eq⟩ ↦ ⟨PQuot.ofWord s * u, ⟨PQuot.ofWord s, rfl, u, hu, rfl⟩,
          PQuot.ofWord t, rfl, eq⟩⟩

theorem optWordToPower_mul_ne_zero_iff {X : Type*} [DecidableEq X]
    (s_opt : Option (FreeSemigroup X)) (U : PowerQuot X) (t_opt : Option (FreeSemigroup X)) :
    optMul (optWordToPower s_opt) U (optWordToPower t_opt) ≠ 0 ↔ U ≠ 0 := by
  cases s_opt <;> cases t_opt <;> simp [optWordToPower, PowerQuot.singleWord_ne_zero]

theorem optWordVars_card_le_optWordLen {X : Type*} [DecidableEq X]
    (s_opt : Option (FreeSemigroup X)) : (optWordVars s_opt).card ≤ optWordLen s_opt := by
  cases s_opt with
  | none => simp [optWordVars, optWordLen]
  | some s =>
    rw [optWordVars, optWordLen, FreeSemigroup.vars_def, ← FreeSemigroup.length_toList]
    exact List.toFinset_card_le _

theorem optPQuotMul_content_subset {X : Type*} [DecidableEq X]
    (s_opt : Option (FreeSemigroup X)) (u : PQuot X) (t_opt : Option (FreeSemigroup X)) :
    (optPQuotMul s_opt u t_opt).content ⊆
      optWordVars s_opt ∪ u.content ∪ optWordVars t_opt := by
  cases s_opt <;> cases t_opt <;> simp [optPQuotMul, optWordVars, PQuot.content_mul]

theorem optPQuotMul_eq_short_decomp {X : Type*} [DecidableEq X]
    {s_opt t_opt : Option (FreeSemigroup X)}
    (hs_len : ∀ s, s_opt = some s → s.length ≤ 4)
    (ht_len : ∀ t, t_opt = some t → t.length ≤ 4)
    {u : PQuot X} {w : FreeSemigroup X} (hw : w.length ≤ 4)
    (heq : optPQuotMul s_opt u t_opt = PQuot.short w hw) :
    ∃ (u' : FreeSemigroup X) (hu' : u'.length ≤ 4),
      u = PQuot.short u' hu' ∧ optWordLen s_opt + u'.length + optWordLen t_opt = w.length := by
  cases s_opt with
  | none =>
    cases t_opt with
    | none => exact ⟨w, hw, heq, by simp [optWordLen]⟩
    | some t =>
      simp only [optPQuotMul, Option.map_none, Option.map_some, optMul_none_some,
        PQuot.ofWord_short (ht_len t rfl)] at heq
      obtain ⟨u', hu', _, _, hu_eq, ht_eq, _, hlen⟩ := PQuot.mul_eq_short_decomp heq
      rw [PQuot.short_inj] at ht_eq; subst ht_eq
      exact ⟨u', hu', hu_eq, by simpa [optWordLen] using hlen⟩
  | some s =>
    cases t_opt with
    | none =>
      simp only [optPQuotMul, Option.map_some, Option.map_none, optMul_some_none,
        PQuot.ofWord_short (hs_len s rfl)] at heq
      obtain ⟨_, _, v', hv', hs_eq, hu_eq, _, hlen⟩ := PQuot.mul_eq_short_decomp heq
      rw [PQuot.short_inj] at hs_eq; subst hs_eq
      exact ⟨v', hv', hu_eq, by simpa [optWordLen] using hlen⟩
    | some t =>
      simp only [optPQuotMul, Option.map_some, optMul_some_some,
        PQuot.ofWord_short (hs_len s rfl), PQuot.ofWord_short (ht_len t rfl)] at heq
      obtain ⟨_, _, _, _, hsu_eq, ht_eq, _, hlen1⟩ := PQuot.mul_eq_short_decomp heq
      rw [PQuot.short_inj] at ht_eq; subst ht_eq
      obtain ⟨_, _, u', hu', hs_eq, hu_eq, _, hlen2⟩ := PQuot.mul_eq_short_decomp hsu_eq
      rw [PQuot.short_inj] at hs_eq; subst hs_eq
      exact ⟨u', hu', hu_eq, by simp [optWordLen]; omega⟩

private lemma fs_lift_congr {α M : Type*} [Semigroup M] {f g : α → M}
    {w : FreeSemigroup α} (h : ∀ a ∈ w.toList, f a = g a) :
    FreeSemigroup.lift f w = FreeSemigroup.lift g w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => rw [FreeSemigroup.lift_of, FreeSemigroup.lift_of]; exact h a (by simp)
  | ih2 a w _ ih =>
    rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
      h a (by simp [FreeSemigroup.toList_mul]),
      ih fun b hb ↦ h b (by simp [FreeSemigroup.toList_mul, hb])]

private lemma evalPQuot_listProd_map_ofWord {m : ℕ} {α : Type*}
    (α0 : ZVar m → HatMirrorWordSemiring 2) (v : α → FreeSemigroup (ZVar m))
    (u : FreeSemigroup α) :
    evalPQuot α0 (listProd (u.toList.map (fun y ↦ PQuot.ofWord (v y))) (by simp)) =
      FreeSemigroup.lift (fun y ↦ FreeSemigroup.lift α0 (v y)) u := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 a => simp [evalPQuot_ofWord]
  | @ih2 a u _ ih =>
    have hmap : ((FreeSemigroup.of a * u).toList.map (fun y ↦ PQuot.ofWord (v y))) =
        PQuot.ofWord (v a) :: u.toList.map (fun y ↦ PQuot.ofWord (v y)) := by simp
    rw [listProd_eq_of_eq hmap _ (List.cons_ne_nil _ _),
      listProd_cons (PQuot.ofWord (v a)) (by simp),
      evalPQuot_mul, evalPQuot_ofWord, ih, map_mul, FreeSemigroup.lift_of]

private lemma evalPQuot_optPQuotMul {m : ℕ} (α : ZVar m → HatMirrorWordSemiring 2)
    (s_opt : Option (FreeSemigroup (ZVar m))) (u : PQuot (ZVar m))
    (t_opt : Option (FreeSemigroup (ZVar m))) :
    evalPQuot α (optPQuotMul s_opt u t_opt) =
      optMul (s_opt.map (FreeSemigroup.lift α)) (evalPQuot α u)
        (t_opt.map (FreeSemigroup.lift α)) := by
  cases s_opt <;> cases t_opt <;> simp [optPQuotMul, evalPQuot_mul, evalPQuot_ofWord]

private lemma hat_mul_eq_of_ne_zero {n : ℕ} {a b : HatMirrorWordSemiring n}
    {w : MirrorWordFlatSemiring n} (hw : w ≠ FlatWordSemiring.zero)
    (hab : a * b = ZeroAdjunction.of w) :
    (∃ a' : MirrorWordFlatSemiring n,
      a' ≠ FlatWordSemiring.zero ∧ a = ZeroAdjunction.of a') ∧
    (∃ b' : MirrorWordFlatSemiring n,
      b' ≠ FlatWordSemiring.zero ∧ b = ZeroAdjunction.of b') := by
  cases a with | zero => simp at hab | of a' =>
  cases b with | zero => simp at hab | of b' =>
  rw [ZeroAdjunction.of_mul_of, ZeroAdjunction.of_inj] at hab
  refine ⟨⟨a', fun h ↦ hw ?_, rfl⟩, ⟨b', fun h ↦ hw ?_, rfl⟩⟩
  · subst h; rw [FlatWordSemiring.zero_eq, zero_mul] at hab; exact hab.symm
  · subst h; rw [FlatWordSemiring.zero_eq, mul_zero] at hab; exact hab.symm

private lemma hat_lift_eq_of_ne_zero {n : ℕ} {α : Type*} (f : α → HatMirrorWordSemiring n)
    (u : FreeSemigroup α) {w : MirrorWordFlatSemiring n} (hw : w ≠ FlatWordSemiring.zero)
    (heq : FreeSemigroup.lift f u = ZeroAdjunction.of w) :
    ∀ y ∈ u.toList,
      ∃ fy : MirrorWordFlatSemiring n,
        fy ≠ FlatWordSemiring.zero ∧ f y = ZeroAdjunction.of fy := by
  induction u using FreeSemigroup.recOnMul generalizing w with
  | ih1 a =>
    rw [FreeSemigroup.lift_of] at heq; intro y hy
    rw [FreeSemigroup.toList_of, List.mem_singleton] at hy; subst hy; exact ⟨w, hw, heq⟩
  | @ih2 a u _ ih =>
    rw [map_mul, FreeSemigroup.lift_of] at heq
    obtain ⟨⟨fa, hfa, hfa_eq⟩, ⟨fu, hfu, hfu_eq⟩⟩ := hat_mul_eq_of_ne_zero hw heq
    intro y hy; rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.singleton_append,
      List.mem_cons] at hy
    exact hy.elim (fun h ↦ h ▸ ⟨fa, hfa, hfa_eq⟩) (ih hfu hfu_eq y)

private lemma hat_lift_eq_hatTop_of_mem {n : ℕ} {α : Type*} (f : α → HatMirrorWordSemiring n)
    (u : FreeSemigroup α) (hne : ∀ y ∈ u.toList, f y ≠ ZeroAdjunction.zero)
    {y₀ : α} (hy₀ : y₀ ∈ u.toList) (htop : f y₀ = hatTop n) :
    FreeSemigroup.lift f u = hatTop n := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 a => rw [FreeSemigroup.toList_of, List.mem_singleton] at hy₀; subst hy₀; simpa using htop
  | @ih2 a u _ ih =>
    rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.singleton_append,
      List.mem_cons] at hy₀
    have hfa : f a ≠ ZeroAdjunction.zero := hne a (by simp)
    have hfu_ne : ∀ y ∈ u.toList, f y ≠ ZeroAdjunction.zero := fun y hy ↦ hne y (by simp [hy])
    have hfu : FreeSemigroup.lift f u ≠ ZeroAdjunction.zero := fun h ↦ by
      obtain ⟨y, hy, hfy⟩ := (zeroAdjunction_lift_eq_zero_iff f u).mp h; exact hfu_ne y hy hfy
    rw [map_mul, FreeSemigroup.lift_of]
    rcases hy₀ with rfl | hyu
    · rw [htop]; cases h : FreeSemigroup.lift f u with
      | zero => exact (hfu h).elim | of z => exact hatTop_mul_of z
    · rw [ih hfu_ne hyu]; cases h : f a with
      | zero => exact (hfa h).elim | of z => exact of_mul_hatTop z

private lemma finsetSum_const_eq {S ι : Type*} [AddIdempSemiring S]
    {s : Finset ι} (hs : s.Nonempty) (c : S) : finsetSum s hs (fun _ ↦ c) = c :=
  natLE_antisymm ((finsetSum_natLE_iff hs _).mpr fun _ _ ↦ natLE_refl c)
    (natLE_finsetSum hs (fun _ ↦ c) hs.choose_spec)

private lemma optMul_flat_ne_zero_cancel {n : ℕ}
    {s_opt t_opt : Option (MirrorWordFlatSemiring n)} {h₁ h₂ : MirrorWordFlatSemiring n}
    (heq : optMul s_opt h₁ t_opt = optMul s_opt h₂ t_opt)
    (hne : optMul s_opt h₁ t_opt ≠ FlatWordSemiring.zero) : h₁ = h₂ := by
  cases s_opt with
  | none => cases t_opt with
    | none => exact heq | some t => exact FlatWordSemiring.mul_right_cancel_of_ne_zero heq hne
  | some s => cases t_opt with
    | none => exact FlatWordSemiring.mul_left_cancel_of_ne_zero heq hne
    | some t =>
      have h1 := FlatWordSemiring.mul_right_cancel_of_ne_zero heq hne
      exact FlatWordSemiring.mul_left_cancel_of_ne_zero h1 fun hz ↦
        hne (by simp [hz, FlatWordSemiring.zero_eq])

private lemma listProd_content_eq_biUnion {X : Type*} [DecidableEq X]
    (gs : List (PQuot X)) (hne : gs ≠ []) :
    (listProd gs hne).content = gs.toFinset.biUnion PQuot.content := by
  induction gs with
  | nil => exact (hne rfl).elim
  | cons a t ih => cases t with
    | nil => simp
    | cons b t' =>
      rw [listProd_cons_cons, PQuot.content_mul, ih (List.cons_ne_nil b t')]
      ext x; simp [Finset.mem_union, Finset.mem_biUnion]

/-- **Lemma `ind:lem:sparse` (Uniform short-word and substitution length bound)**: if
`p ≈ p + w` holds in `Â_2` using `r ≤ k` source variables, `∅ ≠ s p^β t ⊆ S_m`,
`s w^β t ≠ ∅`, and `|Z_m| > 4k`, then `w.length ≤ 4` and every variable in `w` is substituted
by a nonempty set of short words of length at most `4 - (ℓ(s) + ℓ(t))`. -/
theorem sparse_absorption_bound {m r k : ℕ} (hm : 1 ≤ m) (hr : r ≤ k)
    (p : addIdempSemiring.Term (Fin r)) (w : FreeSemigroup (Fin r))
    (hsat : SatisfiesEquation (HatMirrorWordSemiring 2) p (addTerm p w.toTerm))
    (β : Fin r → PowerQuot (ZVar m)) (s_opt t_opt : Option (FreeSemigroup (ZVar m)))
    (hs_len : ∀ s, s_opt = some s → s.length ≤ 4)
    (ht_len : ∀ t, t_opt = some t → t.length ≤ 4)
    (hp_ne : optMul (optWordToPower s_opt) (p.realize β) (optWordToPower t_opt) ≠ 0)
    (hp_sub : ∀ q ∈ optMul (optWordToPower s_opt) (p.realize β) (optWordToPower t_opt),
      ∃ u ∈ sSet m hm, q = PQuot.ofWord u)
    (hw_ne : optMul (optWordToPower s_opt) (FreeSemigroup.lift β w) (optWordToPower t_opt) ≠ 0)
    (hZ : 4 * k < Fintype.card (ZVar m)) :
    w.length ≤ 4 ∧
      ∀ y ∈ w.vars, β y ≠ 0 ∧ ∀ q ∈ β y,
        ∃ (v : FreeSemigroup (ZVar m)) (hv : v.length ≤ 4),
          v.length ≤ 4 - (optWordLen s_opt + optWordLen t_opt) ∧ q = PQuot.short v hv := by
  classical
  have hp_real_ne : p.realize β ≠ 0 := (optWordToPower_mul_ne_zero_iff s_opt _ t_opt).mp hp_ne
  have hw_lift_ne : FreeSemigroup.lift β w ≠ 0 :=
    (optWordToPower_mul_ne_zero_iff s_opt _ t_opt).mp hw_ne
  have hw_vars_ne : ∀ y ∈ w.toList, β y ≠ 0 := (PowerQuot.lift_ne_zero_iff β w).mp hw_lift_ne
  -- Step 1: Remove empty substitution images (`P_surv` / `p₀`).
  let P_surv : Finset (FreeSemigroup (Fin r)) :=
    p.wordSupport.filter (fun u ↦ ∀ y ∈ u.toList, β y ≠ 0)
  have hP_surv : P_surv.Nonempty := by
    obtain ⟨u₀, hu₀, hne₀⟩ := (PowerQuot.realize_ne_zero_iff β p).mp hp_real_ne
    exact ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, hne₀⟩⟩
  let p₀ : addIdempSemiring.Term (Fin r) := finsetToTerm P_surv hP_surv
  have hp₀_supp : p₀.wordSupport = P_surv := wordSupport_finsetToTerm P_surv hP_surv
  have hp₀_sat : SatisfiesEquation (HatMirrorWordSemiring 2) p₀ (addTerm p₀ w.toTerm) := fun g ↦ by
    let g' : Fin r → HatMirrorWordSemiring 2 := fun y ↦
      if β y = 0 then ZeroAdjunction.zero else g y
    have hp_eq : p.realize g' = p₀.realize g := by
      dsimp only [p₀]; rw [realize_eq_finsetSum_wordSupport, realize_finsetToTerm]
      refine natLE_antisymm ((finsetSum_natLE_iff p.wordSupport_nonempty _).mpr fun u hu ↦ ?_)
        ((finsetSum_natLE_iff hP_surv _).mpr fun u hu ↦ ?_)
      · by_cases hus : u ∈ P_surv
        · have hu_eq : FreeSemigroup.lift g' u = FreeSemigroup.lift g u :=
            fs_lift_congr fun y hy ↦ by
              dsimp only [g']
              exact ite_eq_right_iff.mpr fun h ↦ absurd h ((Finset.mem_filter.mp hus).2 y hy)
          rw [hu_eq]
          exact natLE_finsetSum hP_surv (FreeSemigroup.lift g) hus
        · obtain ⟨y, hy, hy0⟩ : ∃ y ∈ u.toList, β y = 0 := by
            by_contra hn; push Not at hn; exact hus (Finset.mem_filter.mpr ⟨hu, hn⟩)
          rw [(zeroAdjunction_lift_eq_zero_iff g' u).mpr ⟨y, hy, by
            dsimp only [g']; exact ite_eq_left_iff.mpr fun h ↦ absurd hy0 h⟩]
          exact zeroAdjunction_natLE_zero _
      · have hus := Finset.mem_filter.mp hu
        have hu_eq : FreeSemigroup.lift g u = FreeSemigroup.lift g' u :=
          fs_lift_congr fun y hy ↦ by
            dsimp only [g']
            exact (ite_eq_right_iff.mpr fun h ↦ absurd h (hus.2 y hy)).symm
        rw [hu_eq]
        exact natLE_finsetSum p.wordSupport_nonempty (FreeSemigroup.lift g') hus.1
    have hw_eq : FreeSemigroup.lift g' w = FreeSemigroup.lift g w :=
      fs_lift_congr fun y hy ↦ by
        dsimp only [g']; exact ite_eq_right_iff.mpr fun h ↦ absurd h (hw_vars_ne y hy)
    have hsat' := hsat g'
    rwa [realize_addTerm, FreeSemigroup.realize_toTerm, hp_eq, hw_eq,
      ← FreeSemigroup.realize_toTerm, ← realize_addTerm] at hsat'
  -- Step 2: Bound every substituted word in `p₀.varFinset`.
  let d := optWordLen s_opt + optWordLen t_opt
  have hvar_bound : ∀ y ∈ p₀.varFinset, β y ≠ 0 ∧ ∀ q ∈ β y,
      ∃ (v : FreeSemigroup (ZVar m)) (hv : v.length ≤ 4),
        v.length ≤ 4 - d ∧ q = PQuot.short v hv := by
    intro y hy
    rw [Term.varFinset_eq_biUnion_vars, hp₀_supp, Finset.mem_biUnion] at hy
    obtain ⟨u₀, hu₀, hyu₀⟩ := hy
    have hu₀_mem := (Finset.mem_filter.mp hu₀).1
    have hu₀_ne := (Finset.mem_filter.mp hu₀).2
    refine ⟨hu₀_ne y (FreeSemigroup.mem_vars.mp hyu₀), fun q hq ↦ ?_⟩
    have hmem_f : ∀ z ∈ u₀.toList, ∃ r0 : PQuot (ZVar m), r0 ∈ β z := fun z hz ↦
      PowerQuot.ne_zero_iff_nonempty.mp (hu₀_ne z hz)
    let gs : List (PQuot (ZVar m)) := u₀.toList.map fun z ↦
      if z = y then q else if hzm : z ∈ u₀.toList then (hmem_f z hzm).choose else q
    have hgs_ne : gs ≠ [] := by simp [gs]
    have hgs_for : List.Forall₂ (fun z r0 ↦ r0 ∈ β z) u₀.toList gs := by
      refine List.forall₂_iff_get.mpr ⟨by simp [gs], fun i h1 h2 ↦ ?_⟩
      simp only [gs, List.get_eq_getElem, List.getElem_map]
      split_ifs with hz hzm
      · exact hz ▸ hq
      · exact (hmem_f u₀.toList[i] hzm).choose_spec
      · exact (hzm (List.getElem_mem h1)).elim
    let qprod := listProd gs hgs_ne
    have hqprod_mem : qprod ∈ p.realize β := by
      rw [realize_eq_finsetSum_wordSupport, PowerQuot.mem_finsetSum_iff]
      exact ⟨u₀, hu₀_mem, (PowerQuot.mem_lift_iff β u₀ qprod).mpr ⟨gs, hgs_ne, hgs_for, rfl⟩⟩
    obtain ⟨us, hus, heq_us⟩ := hp_sub (optPQuotMul s_opt qprod t_opt)
      ((mem_optWordToPower_mul_iff s_opt _ t_opt _).mpr ⟨qprod, hqprod_mem, rfl⟩)
    have hus_len : us.length ≤ 4 := length_mem_sSet_le_four hus
    rw [PQuot.ofWord_short hus_len] at heq_us
    obtain ⟨u', hu', hqp_short, hlen_eq⟩ := optPQuotMul_eq_short_decomp hs_len ht_len hus_len heq_us
    obtain ⟨hshort_gs, hsum_gs⟩ := PQuot.listProd_eq_short_props hgs_ne hqp_short
    have hq_in_gs : q ∈ gs := List.mem_map.mpr ⟨y, FreeSemigroup.mem_vars.mp hyu₀, by simp⟩
    obtain ⟨v, hv, rfl⟩ := hshort_gs q hq_in_gs
    have hv_le_sum : v.length ≤ (gs.map PQuot.len).sum := by
      simpa using List.le_sum_of_mem (List.mem_map.mpr ⟨PQuot.short v hv, hq_in_gs,
        PQuot.len_short v hv⟩)
    exact ⟨v, hv, by dsimp [d]; omega, rfl⟩
  have hd_le_three : d ≤ 3 := by
    obtain ⟨y₀, hy₀⟩ := varFinset_nonempty p₀
    obtain ⟨q₀, hq₀_mem⟩ := PowerQuot.ne_zero_iff_nonempty.mp (hvar_bound y₀ hy₀).1
    obtain ⟨v₀, _, hv₀_len, _⟩ := (hvar_bound y₀ hy₀).2 q₀ hq₀_mem
    have h1 := PQuot.one_le_length v₀; omega
  -- Step 3: Pick one `v_y` per `y ∈ p₀.varFinset` and construct a common old evaluation.
  have hv_ex : ∀ y : Fin r, ∃ v : FreeSemigroup (ZVar m),
      y ∈ p₀.varFinset → v.length ≤ 4 - d ∧
        ∃ hv : v.length ≤ 4, PQuot.short v hv ∈ β y := fun y ↦ by
    by_cases hy : y ∈ p₀.varFinset
    · obtain ⟨q, hq⟩ := PowerQuot.ne_zero_iff_nonempty.mp (hvar_bound y hy).1
      obtain ⟨v, hv, hvlen, rfl⟩ := (hvar_bound y hy).2 q hq
      exact ⟨v, fun _ ↦ ⟨hvlen, hv, hq⟩⟩
    · exact ⟨FreeSemigroup.of .a, fun h ↦ (hy h).elim⟩
  choose v_y hv_y using hv_ex
  let S : Finset (ZVar m) :=
    optWordVars s_opt ∪ optWordVars t_opt ∪ p₀.varFinset.biUnion (fun y ↦ (v_y y).vars)
  have hk1 : 1 ≤ k := by
    obtain ⟨y₀, _⟩ := varFinset_nonempty p₀
    have := y₀.isLt; omega
  have hS_card : S.card ≤ 4 * k := by
    have h1 : S.card ≤ (optWordVars s_opt).card + (optWordVars t_opt).card +
        (p₀.varFinset.biUnion (fun y ↦ (v_y y).vars)).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h2 : (p₀.varFinset.biUnion (fun y ↦ (v_y y).vars)).card ≤ p₀.varFinset.card * (4 - d) := by
      refine Finset.card_biUnion_le.trans ?_
      have hsum : (∑ y ∈ p₀.varFinset, (v_y y).vars.card) ≤ ∑ _y ∈ p₀.varFinset, (4 - d) :=
        Finset.sum_le_sum fun y hy ↦ by
          rw [FreeSemigroup.vars_def]
          refine (List.toFinset_card_le _).trans ?_
          rw [FreeSemigroup.length_toList]; exact (hv_y y hy).1
      simpa [Finset.sum_const, smul_eq_mul] using hsum
    have h3 : p₀.varFinset.card ≤ k := by
      have hc : p₀.varFinset.card ≤ (Finset.univ : Finset (Fin r)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at hc; exact hc.trans hr
    have hs_c := optWordVars_card_le_optWordLen s_opt
    have ht_c := optWordVars_card_le_optWordLen t_opt
    have hquad : d + k * (4 - d) ≤ 4 * k := by
      zify [hd_le_three, show d ≤ 4 by omega]; nlinarith
    have hmid : d + p₀.varFinset.card * (4 - d) ≤ d + k * (4 - d) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ h3) d
    have hd_eq : optWordLen s_opt + optWordLen t_opt = d := rfl
    omega
  have hS_ssubset : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hEq ↦ by
    have := congrArg Finset.card hEq; rw [Finset.card_univ] at this; omega
  have hu_prop : ∀ u ∈ P_surv, ∃ us ∈ sSet m hm,
      optPQuotMul s_opt (listProd (u.toList.map (fun y ↦ PQuot.ofWord (v_y y))) (by simp))
        t_opt = PQuot.ofWord us ∧ us.vars ⊆ S := fun u hu ↦ by
    have hgs_for : List.Forall₂ (fun y q ↦ q ∈ β y) u.toList
        (u.toList.map (fun y ↦ PQuot.ofWord (v_y y))) := by
      refine List.forall₂_iff_get.mpr ⟨by simp, fun i h1 h2 ↦ ?_⟩
      have hy_var : u.toList[i] ∈ p₀.varFinset := by
        rw [Term.varFinset_eq_biUnion_vars, hp₀_supp, Finset.mem_biUnion]
        exact ⟨u, hu, FreeSemigroup.mem_vars.mpr (List.getElem_mem h1)⟩
      obtain ⟨_, hv, hmem⟩ := hv_y u.toList[i] hy_var
      simp only [List.get_eq_getElem, List.getElem_map, PQuot.ofWord_short hv]
      exact hmem
    let qprod := listProd (u.toList.map (fun y ↦ PQuot.ofWord (v_y y))) (by simp)
    have hqprod_mem : qprod ∈ p.realize β := by
      rw [realize_eq_finsetSum_wordSupport, PowerQuot.mem_finsetSum_iff]
      exact ⟨u, (Finset.mem_filter.mp hu).1,
        (PowerQuot.mem_lift_iff β u qprod).mpr ⟨_, by simp, hgs_for, rfl⟩⟩
    obtain ⟨us, hus, heq_us⟩ := hp_sub (optPQuotMul s_opt qprod t_opt)
      ((mem_optWordToPower_mul_iff s_opt _ t_opt _).mpr ⟨qprod, hqprod_mem, rfl⟩)
    refine ⟨us, hus, heq_us, ?_⟩
    rw [← PQuot.content_ofWord us, ← heq_us]
    refine (optPQuotMul_content_subset s_opt qprod t_opt).trans (Finset.union_subset
      (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) ?_)
      (Finset.subset_union_right.trans Finset.subset_union_left))
    rw [listProd_content_eq_biUnion]; intro z hz
    simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at hz
    rcases hz with ⟨_, ⟨y, hy, rfl⟩, hz⟩; rw [PQuot.content_ofWord] at hz
    have hy_var : y ∈ p₀.varFinset := by
      rw [Term.varFinset_eq_biUnion_vars, hp₀_supp, Finset.mem_biUnion]
      exact ⟨u, hu, FreeSemigroup.mem_vars.mpr hy⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy_var, hz⟩)
  let u₀ : FreeSemigroup (Fin r) := hP_surv.choose
  have hu₀ : u₀ ∈ P_surv := hP_surv.choose_spec
  have ha_S : ZVar.a ∈ S := by
    obtain ⟨us, hus, _, husS⟩ := hu_prop u₀ hu₀
    exact husS (a_mem_vars_of_mem_sSet hus)
  obtain ⟨α, hα⟩ := exists_eval_sSet_eq_word2abba hm hS_ssubset ha_S
  let w_abba : MirrorWordFlatSemiring 2 := flatWord2 [0, 1, 1, 0] (by simp) (by decide)
  have hw_abba_ne : w_abba ≠ FlatWordSemiring.zero := FlatWordSemiring.word_ne_zero _ _
  have hval_u : ∀ u ∈ P_surv, optMul (s_opt.map (FreeSemigroup.lift α))
      (FreeSemigroup.lift (fun y ↦ FreeSemigroup.lift α (v_y y)) u)
      (t_opt.map (FreeSemigroup.lift α)) = ZeroAdjunction.of w_abba := fun u hu ↦ by
    obtain ⟨us, hus, heq_us, husS⟩ := hu_prop u hu
    rw [← evalPQuot_listProd_map_ofWord α v_y u, ← evalPQuot_optPQuotMul, heq_us, evalPQuot_ofWord]
    exact hα us hus husS
  have hs_flat_ex : ∃ s_flat : Option (MirrorWordFlatSemiring 2),
      s_opt.map (FreeSemigroup.lift α) = s_flat.map ZeroAdjunction.of := by
    have h0 := hval_u u₀ hu₀
    cases s_opt with | none => exact ⟨none, rfl⟩ | some s => cases t_opt with
      | none => obtain ⟨⟨sf, _, hsf⟩, _⟩ := hat_mul_eq_of_ne_zero hw_abba_ne h0
                exact ⟨some sf, by simpa using hsf⟩
      | some t => obtain ⟨⟨_, h1_ne, h1⟩, _⟩ := hat_mul_eq_of_ne_zero hw_abba_ne h0
                  obtain ⟨⟨sf, _, hsf⟩, _⟩ := hat_mul_eq_of_ne_zero h1_ne h1
                  exact ⟨some sf, by simpa using hsf⟩
  have ht_flat_ex : ∃ t_flat : Option (MirrorWordFlatSemiring 2),
      t_opt.map (FreeSemigroup.lift α) = t_flat.map ZeroAdjunction.of := by
    have h0 := hval_u u₀ hu₀
    cases t_opt with | none => exact ⟨none, rfl⟩ | some t => cases s_opt with
      | none => obtain ⟨_, ⟨tf, _, htf⟩⟩ := hat_mul_eq_of_ne_zero hw_abba_ne h0
                exact ⟨some tf, by simpa using htf⟩
      | some s => obtain ⟨_, ⟨tf, _, htf⟩⟩ := hat_mul_eq_of_ne_zero hw_abba_ne h0
                  exact ⟨some tf, by simpa using htf⟩
  obtain ⟨s_flat, hs_flat⟩ := hs_flat_ex
  obtain ⟨t_flat, ht_flat⟩ := ht_flat_ex
  have hy_flat : ∀ y ∈ p₀.varFinset, ∃ gy : MirrorWordFlatSemiring 2,
      gy ≠ FlatWordSemiring.zero ∧ FreeSemigroup.lift α (v_y y) = ZeroAdjunction.of gy := by
    intro y hy
    rw [Term.varFinset_eq_biUnion_vars, hp₀_supp, Finset.mem_biUnion] at hy
    obtain ⟨u, hu, hyu⟩ := hy; have h0 := hval_u u hu
    have hmid_ne : ∃ mu : MirrorWordFlatSemiring 2, mu ≠ FlatWordSemiring.zero ∧
        FreeSemigroup.lift (fun y ↦ FreeSemigroup.lift α (v_y y)) u =
          ZeroAdjunction.of mu := by
      cases hs_eq : s_opt with
      | none => cases ht_eq : t_opt with
        | none => rw [hs_eq, ht_eq] at h0; exact ⟨w_abba, hw_abba_ne, h0⟩
        | some t => rw [hs_eq, ht_eq] at h0; exact (hat_mul_eq_of_ne_zero hw_abba_ne h0).1
      | some s => cases ht_eq : t_opt with
        | none => rw [hs_eq, ht_eq] at h0; exact (hat_mul_eq_of_ne_zero hw_abba_ne h0).2
        | some t => rw [hs_eq, ht_eq] at h0
                    obtain ⟨⟨_, h1_ne, h1⟩, _⟩ := hat_mul_eq_of_ne_zero hw_abba_ne h0
                    exact (hat_mul_eq_of_ne_zero h1_ne h1).2
    obtain ⟨mu, hmu_ne, hmu⟩ := hmid_ne
    exact hat_lift_eq_of_ne_zero (fun z ↦ FreeSemigroup.lift α (v_y z)) u hmu_ne hmu
      y (FreeSemigroup.mem_vars.mp hyu)
  let flatOfHat : HatMirrorWordSemiring 2 → MirrorWordFlatSemiring 2
    | .zero => FlatWordSemiring.zero | .of x => x
  let γ_flat : Fin r → MirrorWordFlatSemiring 2 := fun y ↦
    if y ∈ p₀.varFinset then flatOfHat (FreeSemigroup.lift α (v_y y)) else FlatWordSemiring.zero
  have hγ_eq : ∀ y ∈ p₀.varFinset,
      ZeroAdjunction.of (γ_flat y) = FreeSemigroup.lift α (v_y y) := fun y hy ↦ by
    obtain ⟨gy, _, hgy⟩ := hy_flat y hy; simp [γ_flat, hy, hgy, flatOfHat]
  have hopt_of : ∀ u ∈ P_surv,
      optMul s_flat (FreeSemigroup.lift γ_flat u) t_flat = w_abba := fun u hu ↦ by
    have h0 := hval_u u hu; rw [hs_flat, ht_flat] at h0
    have hlift_eq : FreeSemigroup.lift (fun y ↦ FreeSemigroup.lift α (v_y y)) u =
        ZeroAdjunction.of (FreeSemigroup.lift γ_flat u) := by
      rw [← zeroAdjunction_lift_of_comp]
      exact fs_lift_congr fun y hy ↦ (hγ_eq y (by
        rw [Term.varFinset_eq_biUnion_vars, hp₀_supp, Finset.mem_biUnion]
        exact ⟨u, hu, FreeSemigroup.mem_vars.mpr hy⟩)).symm
    rw [hlift_eq] at h0
    have hof_mul : optMul (s_flat.map ZeroAdjunction.of)
        (ZeroAdjunction.of (FreeSemigroup.lift γ_flat u)) (t_flat.map ZeroAdjunction.of) =
        ZeroAdjunction.of (optMul s_flat (FreeSemigroup.lift γ_flat u) t_flat) := by
      cases s_flat <;> cases t_flat <;>
        simp only [Option.map_none, Option.map_some, optMul_none_none, optMul_none_some,
          optMul_some_none, optMul_some_some, ZeroAdjunction.of_mul_of]
    rw [hof_mul, ZeroAdjunction.of_inj] at h0; exact h0
  let h_flat : MirrorWordFlatSemiring 2 := FreeSemigroup.lift γ_flat u₀
  have hh_ne : h_flat ≠ FlatWordSemiring.zero := fun hz ↦ by
    have h0 := hopt_of u₀ hu₀; change optMul s_flat h_flat t_flat = w_abba at h0; rw [hz] at h0
    have hzero : optMul s_flat FlatWordSemiring.zero t_flat = FlatWordSemiring.zero := by
      cases s_flat <;> cases t_flat <;> simp [FlatWordSemiring.zero_eq]
    exact hw_abba_ne (h0.symm.trans hzero)
  have hu_const : ∀ u ∈ P_surv, FreeSemigroup.lift γ_flat u = h_flat := fun u hu ↦
    optMul_flat_ne_zero_cancel ((hopt_of u hu).trans (hopt_of u₀ hu₀).symm)
      ((hopt_of u hu).symm ▸ hw_abba_ne)
  have hp₀_flat_val : ∀ (γ : Fin r → HatMirrorWordSemiring 2),
      (∀ y ∈ p₀.varFinset, γ y = ZeroAdjunction.of (γ_flat y)) →
      p₀.realize γ = ZeroAdjunction.of h_flat := fun γ hγ ↦ by
    dsimp only [p₀]; rw [realize_finsetToTerm]
    refine (finsetSum_congr hP_surv hP_surv rfl fun u hu ↦ ?_).trans
      (finsetSum_const_eq hP_surv (ZeroAdjunction.of h_flat))
    have hcon := fs_lift_congr fun y hy ↦ hγ y (by
      rw [Term.varFinset_eq_biUnion_vars, hp₀_supp, Finset.mem_biUnion]
      exact ⟨u, hu, FreeSemigroup.mem_vars.mpr hy⟩)
    have hcomp : (fun y ↦ ZeroAdjunction.of (γ_flat y)) = ZeroAdjunction.of ∘ γ_flat := rfl
    rw [hcon, hcomp, zeroAdjunction_lift_of_comp, hu_const u hu]
  -- Step 4: Bound `w.vars ⊆ p₀.varFinset` and `w.length ≤ 4`.
  have hw_sub_vars : w.vars ⊆ p₀.varFinset := fun y₀ hy₀ ↦ by
    by_contra hy₀_not
    let γ' : Fin r → HatMirrorWordSemiring 2 := fun y ↦
      if y ∈ p₀.varFinset then ZeroAdjunction.of (γ_flat y) else hatTop 2
    have hp₀_val := hp₀_flat_val γ' fun y hy ↦ by simp [γ', hy]
    have hγ'_ne : ∀ y ∈ w.toList, γ' y ≠ ZeroAdjunction.zero := fun y _ ↦ by
      dsimp only [γ']
      split_ifs <;> [exact ZeroAdjunction.of_ne_zero _; exact hatTop_ne_zero 2]
    have hw_top := hat_lift_eq_hatTop_of_mem γ' w hγ'_ne (FreeSemigroup.mem_vars.mp hy₀)
      (by simp [γ', hy₀_not])
    have hcontra := hp₀_sat γ'
    rw [realize_addTerm, FreeSemigroup.realize_toTerm, hp₀_val, hw_top, add_hatTop_right,
      hatTop_def, ZeroAdjunction.of_inj] at hcontra
    exact hh_ne hcontra
  have hw_len : w.length ≤ 4 := by
    by_contra hlen
    have h5 : 2 * 2 < w.toList.length := by rw [FreeSemigroup.length_toList]; omega
    have hcontra := hp₀_sat (ZeroAdjunction.of ∘ γ_flat)
    rw [realize_addTerm, FreeSemigroup.realize_toTerm,
      hp₀_flat_val (ZeroAdjunction.of ∘ γ_flat) (fun _ _ ↦ rfl),
      zeroAdjunction_lift_of_comp,
      lift_mirrorWordFlat_eq_zero_of_length_gt (by decide : 1 ≤ 2) γ_flat w h5,
      ← hatTop_def, add_hatTop_right, hatTop_def, ZeroAdjunction.of_inj] at hcontra
    exact hh_ne hcontra
  exact ⟨hw_len, fun y hy ↦ hvar_bound y (hw_sub_vars hy)⟩

end RealizationAndSparseBound

/-! ### Uniform Variable-Count Obstruction (`ind:thm:bound`) -/

section UniformObstruction

private lemma exists_opt_mul_mem {X : Type*} [DecidableEq X]
    (M : Option (PowerQuot X)) (U : PowerQuot X) (N : Option (PowerQuot X)) {q : PQuot X}
    (hq : q ∈ optMul M U N) :
    ∃ (m_opt : Option (PQuot X)) (u : PQuot X) (n_opt : Option (PQuot X)),
      (∀ m0, m_opt = some m0 → ∃ M', M = some M' ∧ m0 ∈ M') ∧
      (M = none ↔ m_opt = none) ∧ u ∈ U ∧
      (∀ n0, n_opt = some n0 → ∃ N', N = some N' ∧ n0 ∈ N') ∧
      (N = none ↔ n_opt = none) ∧ optMul m_opt u n_opt = q := by
  cases M with
  | none => cases N with
    | none => exact ⟨none, q, none, (fun _ h ↦ by cases h),
        ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, hq, (fun _ h ↦ by cases h),
        ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl⟩
    | some N' =>
      rw [optMul_none_some, PowerQuot.mem_mul] at hq
      rcases hq with ⟨u, hu, n0, hn0, rfl⟩
      exact ⟨none, u, some n0, (fun _ h ↦ by cases h), ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
        hu, (fun _ h ↦ by cases h; exact ⟨N', rfl, hn0⟩),
        ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩, rfl⟩
  | some M' => cases N with
    | none =>
      rw [optMul_some_none, PowerQuot.mem_mul] at hq
      rcases hq with ⟨m0, hm0, u, hu, rfl⟩
      exact ⟨some m0, u, none, (fun _ h ↦ by cases h; exact ⟨M', rfl, hm0⟩),
        ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩, hu,
        (fun _ h ↦ by cases h), ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl⟩
    | some N' =>
      rw [optMul_some_some, PowerQuot.mem_mul] at hq
      rcases hq with ⟨mu, hmu, n0, hn0, rfl⟩
      rw [PowerQuot.mem_mul] at hmu
      rcases hmu with ⟨m0, hm0, u, hu, rfl⟩
      exact ⟨some m0, u, some n0, (fun _ h ↦ by cases h; exact ⟨M', rfl, hm0⟩),
        ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩, hu,
        (fun _ h ↦ by cases h; exact ⟨N', rfl, hn0⟩),
        ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩, rfl⟩

private lemma opt_mul_mem_of_mem {X : Type*} [DecidableEq X]
    {M : Option (PowerQuot X)} {U : PowerQuot X} {N : Option (PowerQuot X)}
    {m_opt : Option (PQuot X)} {u : PQuot X} {n_opt : Option (PQuot X)}
    (hm : ∀ m0, m_opt = some m0 → ∃ M', M = some M' ∧ m0 ∈ M') (hmn : M = none ↔ m_opt = none)
    (hu : u ∈ U)
    (hn : ∀ n0, n_opt = some n0 → ∃ N', N = some N' ∧ n0 ∈ N') (hnn : N = none ↔ n_opt = none) :
    optMul m_opt u n_opt ∈ optMul M U N := by
  cases M with
  | none =>
    obtain rfl : m_opt = none := hmn.mp rfl
    cases N with
    | none => obtain rfl : n_opt = none := hnn.mp rfl; exact hu
    | some N' => cases n_opt with
      | none => exact False.elim (by cases hnn.mpr rfl)
      | some n0 =>
        obtain ⟨N'', hN'', hn0⟩ := hn n0 rfl; cases hN''
        exact PowerQuot.mem_mul.mpr ⟨u, hu, n0, hn0, rfl⟩
  | some M' => cases m_opt with
    | none => exact False.elim (by cases hmn.mpr rfl)
    | some m0 =>
      obtain ⟨M'', hM'', hm0⟩ := hm m0 rfl; cases hM''
      cases N with
      | none => obtain rfl : n_opt = none := hnn.mp rfl
                exact PowerQuot.mem_mul.mpr ⟨m0, hm0, u, hu, rfl⟩
      | some N' => cases n_opt with
        | none => exact False.elim (by cases hnn.mpr rfl)
        | some n0 =>
          obtain ⟨N'', hN'', hn0⟩ := hn n0 rfl; cases hN''
          exact PowerQuot.mem_mul.mpr ⟨m0 * u, PowerQuot.mem_mul.mpr ⟨m0, hm0, u, hu, rfl⟩,
            n0, hn0, rfl⟩

private lemma pquot_optMul_eq_short_decomp {X : Type*} [DecidableEq X]
    {m_opt n_opt : Option (PQuot X)} {u : PQuot X} {w : FreeSemigroup X} {hw : w.length ≤ 4}
    (heq : optMul m_opt u n_opt = PQuot.short w hw) :
    (∀ m0, m_opt = some m0 → ∃ s hs, m0 = PQuot.short s hs) ∧
    (∀ n0, n_opt = some n0 → ∃ t ht, n0 = PQuot.short t ht) := by
  cases m_opt with
  | none => cases n_opt with
    | none => exact ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩
    | some n0 =>
      obtain ⟨_, _, t, ht, _, hn, _, _⟩ := PQuot.mul_eq_short_decomp heq
      exact ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h; exact ⟨t, ht, hn⟩)⟩
  | some m0 => cases n_opt with
    | none =>
      obtain ⟨s, hs, _, _, hm, _, _, _⟩ := PQuot.mul_eq_short_decomp heq
      exact ⟨(fun _ h ↦ by cases h; exact ⟨s, hs, hm⟩), (fun _ h ↦ by cases h)⟩
    | some n0 =>
      obtain ⟨mu, _, t, ht, hmu, hn, _, _⟩ := PQuot.mul_eq_short_decomp heq
      obtain ⟨s, hs, _, _, hm, _, _, _⟩ := PQuot.mul_eq_short_decomp hmu
      exact ⟨(fun _ h ↦ by cases h; exact ⟨s, hs, hm⟩),
        (fun _ h ↦ by cases h; exact ⟨t, ht, hn⟩)⟩

private lemma list_sum_le_length_mul {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih fun x hx ↦ h x (by simp [hx])
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- No single `MonoAbsorbStep` crosses from `F_m` to `F_m + λ_{Z_m}` when
`|Z_m| > max(4k, 16)`. -/
theorem no_crossing_monoAbsorb {m k : ℕ} (hm : 2 ≤ m)
    (hZ : max (4 * k) 16 < Fintype.card (ZVar m))
    {U V : PowerQuot (ZVar m)}
    (hU : U ∈ fiberShortSet m (by omega)) (hV : V ∈ fiberLongSet m (by omega)) :
    ¬ MonoAbsorbStep k (ZVar m) U V := by
  classical
  intro hstep
  have hm1 : 1 ≤ m := by omega
  obtain ⟨E, M, N, r, p, w, β, hr, hsat, rfl, rfl⟩ :=
    dirMonoAbsorbStep_of_crossing hm1 hU hV hstep
  have hnot_in : lambdaFull m ∉ optAdd E (optMul M (p.realize β) N) :=
    lambdaFull_notMem_of_mem_fiberShortSet hU
  have hin : lambdaFull m ∈ optAdd E (optMul M ((addTerm p w.toTerm).realize β) N) :=
    lambdaFull_mem_of_mem_fiberLongSet hV
  have hin_mul : lambdaFull m ∈ optMul M ((addTerm p w.toTerm).realize β) N := by
    cases E with
    | none => exact hin
    | some e =>
      rw [optAdd_some, PowerQuot.mem_add] at hin
      exact hin.resolve_left fun hle ↦ hnot_in (PowerQuot.mem_add.mpr (Or.inl hle))
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, optMul_add, PowerQuot.mem_add] at hin_mul
  have hin_w : lambdaFull m ∈ optMul M (FreeSemigroup.lift β w) N :=
    hin_mul.resolve_left fun hle ↦
      hnot_in (PowerQuot.natLE_iff_subset.mp (natLE_optAdd_right E _) hle)
  have hw_lift_ne : FreeSemigroup.lift β w ≠ 0 := PowerQuot.ne_zero_iff_nonempty.mpr (by
    obtain ⟨_, u, _, _, _, hu, _, _, _⟩ := exists_opt_mul_mem M _ N hin_w; exact ⟨u, hu⟩)
  have hp_real_ne : p.realize β ≠ 0 := by
    intro hp0
    let τ : ZVar m → HatMirrorWordSemiring 2 := fun _ ↦ hatTop 2
    have hsat_τ := hsat (evalExtensionHom τ ∘ β)
    rw [HomClass.realize_term (evalExtensionHom τ), HomClass.realize_term (evalExtensionHom τ),
      realize_addTerm, FreeSemigroup.realize_toTerm, hp0, evalExtensionHom_const_hatTop,
      evalExtensionHom_const_hatTop] at hsat_τ
    simp [hw_lift_ne] at hsat_τ
  obtain ⟨m_opt, w_elt, n_opt, hm_ex, hm_none, hw_elt, hn_ex, hn_none, hmw_eq⟩ :=
    exists_opt_mul_mem M (FreeSemigroup.lift β w) N hin_w
  obtain ⟨p_elt, hp_elt⟩ := PowerQuot.ne_zero_iff_nonempty.mp hp_real_ne
  have hmpn_in_U : optMul m_opt p_elt n_opt ∈ optAdd E (optMul M (p.realize β) N) :=
    PowerQuot.natLE_iff_subset.mp (natLE_optAdd_right E _)
      (opt_mul_mem_of_mem hm_ex hm_none hp_elt hn_ex hn_none)
  obtain ⟨u_p, hu_p, heq_up⟩ := mem_sSet_of_mem_fiberShortSet hU hmpn_in_U
  rw [PQuot.ofWord_short (length_mem_sSet_le_four hu_p)] at heq_up
  obtain ⟨hm_short, hn_short⟩ := pquot_optMul_eq_short_decomp heq_up
  let s_opt : Option (FreeSemigroup (ZVar m)) := m_opt.map fun
    | .short s _ => s | .long _ _ => FreeSemigroup.of .a
  let t_opt : Option (FreeSemigroup (ZVar m)) := n_opt.map fun
    | .short t _ => t | .long _ _ => FreeSemigroup.of .a
  have hs_len : ∀ s, s_opt = some s → s.length ≤ 4 := fun s hs ↦ by
    cases hm_m : m_opt with
    | none => simp [s_opt, hm_m] at hs
    | some m0 =>
      obtain ⟨s0, hs0, rfl⟩ := hm_short m0 hm_m
      dsimp only [s_opt] at hs; rw [hm_m] at hs; cases hs; exact hs0
  have ht_len : ∀ t, t_opt = some t → t.length ≤ 4 := fun t ht ↦ by
    cases hn_n : n_opt with
    | none => simp [t_opt, hn_n] at ht
    | some n0 =>
      obtain ⟨t0, ht0, rfl⟩ := hn_short n0 hn_n
      dsimp only [t_opt] at ht; rw [hn_n] at ht; cases ht; exact ht0
  have hm_map : s_opt.map PQuot.ofWord = m_opt := by
    cases hm_m : m_opt with
    | none => simp [s_opt, hm_m]
    | some m0 =>
      obtain ⟨s0, hs0, rfl⟩ := hm_short m0 hm_m
      simp [s_opt, hm_m, PQuot.ofWord_short hs0]
  have hn_map : t_opt.map PQuot.ofWord = n_opt := by
    cases hn_n : n_opt with
    | none => simp [t_opt, hn_n]
    | some n0 =>
      obtain ⟨t0, ht0, rfl⟩ := hn_short n0 hn_n
      simp [t_opt, hn_n, PQuot.ofWord_short ht0]
  have hopt_eq : ∀ q : PQuot (ZVar m), optPQuotMul s_opt q t_opt = optMul m_opt q n_opt :=
    fun q ↦ by simp only [optPQuotMul, hm_map, hn_map]
  have hd_le_three : optWordLen s_opt + optWordLen t_opt ≤ 3 := by
    have heq' : optPQuotMul s_opt p_elt t_opt = PQuot.short u_p (length_mem_sSet_le_four hu_p) :=
      (hopt_eq p_elt).trans heq_up
    obtain ⟨u', _, _, hlen⟩ := optPQuotMul_eq_short_decomp hs_len ht_len
      (length_mem_sSet_le_four hu_p) heq'
    have h1 := PQuot.one_le_length u'
    have h4 := length_mem_sSet_le_four hu_p
    omega
  have hp_sub : ∀ q ∈ optMul (optWordToPower s_opt) (p.realize β) (optWordToPower t_opt),
      ∃ u ∈ sSet m hm1, q = PQuot.ofWord u := fun q hq ↦ by
    obtain ⟨q₀, hq₀, hqq₀⟩ := (mem_optWordToPower_mul_iff s_opt (p.realize β) t_opt q).mp hq
    rw [hopt_eq] at hqq₀
    exact mem_sSet_of_mem_fiberShortSet hU (PowerQuot.natLE_iff_subset.mp
      (natLE_optAdd_right E _) (hqq₀ ▸ opt_mul_mem_of_mem hm_ex hm_none hq₀ hn_ex hn_none))
  obtain ⟨hw_len, hw_vars_bound⟩ := sparse_absorption_bound hm1 hr p w hsat β s_opt t_opt
    hs_len ht_len ((optWordToPower_mul_ne_zero_iff s_opt _ t_opt).mpr hp_real_ne)
    hp_sub ((optWordToPower_mul_ne_zero_iff s_opt _ t_opt).mpr hw_lift_ne)
    (lt_of_le_of_lt (le_max_left _ _) hZ)
  obtain ⟨gs, hgs_ne, hgs_for, rfl⟩ := (PowerQuot.mem_lift_iff β w w_elt).mp hw_elt
  have hgs_short : ∀ q ∈ gs, ∃ (v : FreeSemigroup (ZVar m)) (hv : v.length ≤ 4),
      q = PQuot.short v hv := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    obtain ⟨hlen_eq, hget⟩ := List.forall₂_iff_get.mp hgs_for
    have hi_w : i < w.toList.length := hlen_eq.symm ▸ hi
    obtain ⟨v, hv, _, heqv⟩ := (hw_vars_bound _ (FreeSemigroup.mem_vars.mpr
      (List.getElem_mem hi_w))).2 gs[i] (by
        simpa only [List.get_eq_getElem] using hget i hi_w hi)
    exact ⟨v, hv, heqv⟩
  have hgs_len_bound : ∀ q ∈ gs, q.len ≤ 4 - (optWordLen s_opt + optWordLen t_opt) := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    obtain ⟨hlen_eq, hget⟩ := List.forall₂_iff_get.mp hgs_for
    have hi_w : i < w.toList.length := hlen_eq.symm ▸ hi
    obtain ⟨v, hv, hvlen, heqv⟩ := (hw_vars_bound _ (FreeSemigroup.mem_vars.mpr
      (List.getElem_mem hi_w))).2 gs[i] (by
        simpa only [List.get_eq_getElem] using hget i hi_w hi)
    rw [heqv, PQuot.len_short]; exact hvlen
  have hcard_le : Fintype.card (ZVar m) ≤
      optWordLen s_opt + optWordLen t_opt + (gs.map PQuot.len).sum := by
    have hlam : optPQuotMul s_opt (listProd gs hgs_ne) t_opt = lambdaFull m :=
      (hopt_eq _).trans hmw_eq
    have hcard_eq : Fintype.card (ZVar m) =
        (optPQuotMul s_opt (listProd gs hgs_ne) t_opt).content.card := by
      rw [hlam]
      exact Finset.card_univ.symm
    rw [hcard_eq]
    refine (Finset.card_le_card (optPQuotMul_content_subset s_opt _ t_opt)).trans ?_
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (optWordVars_card_le_optWordLen s_opt)
        (PQuot.listProd_content_card_le hgs_ne hgs_short)))
      (optWordVars_card_le_optWordLen t_opt)).trans (by omega))
  have hsum_le : (gs.map PQuot.len).sum ≤
      4 * (4 - (optWordLen s_opt + optWordLen t_opt)) := by
    have h1 := list_sum_le_length_mul (l := gs.map PQuot.len)
      (B := 4 - (optWordLen s_opt + optWordLen t_opt)) fun x hx ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hgs_len_bound q hq
    have hgs_len_eq : gs.length = w.length := by
      rw [← hgs_for.length_eq, FreeSemigroup.length_toList]
    rw [List.length_map, hgs_len_eq] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hw_len)
  have hcard_16 : Fintype.card (ZVar m) ≤ 16 := by omega
  exact absurd (lt_of_le_of_lt (le_max_right _ _) hZ) (Nat.not_lt_of_ge hcard_16)

private lemma exists_chain_crossing_invar {α : Type*} {R : α → α → Prop} {P Q : α → Prop}
    (hP_invar : ∀ ⦃x y : α⦄, R x y → P x → P y) {a b : α}
    (h : Relation.ReflTransGen R a b) (haP : P a) (haQ : Q a) (hbQ : ¬ Q b) :
    ∃ x y : α, R x y ∧ P x ∧ Q x ∧ P y ∧ ¬ Q y := by
  induction h with
  | refl => exact (hbQ haQ).elim
  | @tail y z hy hs ih =>
    have hyP : P y := by
      clear hs ih; induction hy with
      | refl => exact haP | tail _ hstep hih => exact hP_invar hstep hih
    have hzP : P z := hP_invar hs hyP
    by_cases hyQ : Q y
    · exact ⟨y, z, hs, hyP, hyQ, hzP, hbQ⟩
    · exact ih hyQ

/-- **Theorem `ind:thm:bound` (Uniform variable-count obstruction)**: for `m ≥ 2` and
`2m + 2 = |Z_m| > max(4k, 16)` (in particular for `k ≥ 1`), no Mal'cev polynomial step from
`localGenRel k (ZVar m)` can cross from `F_m` to `F_m + λ_{Z_m}`. -/
theorem no_crossing_malcevStep {m k : ℕ} (hm : 2 ≤ m)
    (hZ : max (4 * k) 16 < Fintype.card (ZVar m))
    {U V : PowerQuot (ZVar m)}
    (hU : U ∈ fiberShortSet m (by omega)) (hV : V ∈ fiberLongSet m (by omega)) :
    ¬ Congruence.MalcevStep addIdempSemiring (localGenRel k (ZVar m)) U V := by
  intro hmal
  have hm1 : 1 ≤ m := by omega
  have hchain := malcevStep_localGenRel_to_monoAbsorb hmal
  have hV_not_short : V ∉ fiberShortSet m hm1 :=
    Finset.disjoint_right.mp (disjoint_fiberShortSet_fiberLongSet hm1) hV
  have hP_invar : ∀ ⦃x y : PowerQuot (ZVar m)⦄, MonoAbsorbStep k (ZVar m) x y →
      kernelCongruence m (qPow m) x → kernelCongruence m (qPow m) y := fun x y hs hx ↦
    (kernelCongruence m).trans hx (kernelCongruence_of_monoAbsorbStep hs)
  have hU_ker : kernelCongruence m (qPow m) U := (kernelCongruence_qPow_iff hm).mpr (Or.inl hU)
  obtain ⟨X, Y, hXY, _, hX_short, hY_ker, hY_not_short⟩ :=
    exists_chain_crossing_invar hP_invar hchain hU_ker hU hV_not_short
  have hY_long : Y ∈ fiberLongSet m hm1 :=
    ((kernelCongruence_qPow_iff hm).mp hY_ker).resolve_left hY_not_short
  exact no_crossing_monoAbsorb hm hZ hX_short hY_long hXY

/-- Under `m ≥ 2` and `|Z_m| > max(4k, 16)`, `Theta_{k, Z_m}` does not identify `Q_m` with
`Q_m + K_m`. -/
theorem not_localCongruence_qPow_add_kPow {m k : ℕ} (hm : 2 ≤ m)
    (hZ : max (4 * k) 16 < Fintype.card (ZVar m)) :
    ¬ localCongruence k (ZVar m) (qPow m) (qPow m + kPow m) := by
  intro hloc
  obtain ⟨U, hU, V, hV, hmal⟩ := exists_crossing_of_localCongruence hm hloc
  exact no_crossing_malcevStep hm hZ hU hV hmal

end UniformObstruction

/-! ### Finite Countermodels and Infinite Axiomatic Rank Consequences (`§3.5`) -/

section Consequences

/-- Finite local countermodel `D_k = D_{k, Z_{max(2k, 8)}}` (`§3.5`). -/
abbrev counterModel (k : ℕ) : Type := LocalQuotient k (ZVar (max (2 * k) 8))

theorem finite_counterModel (k : ℕ) : Finite (counterModel k) := inferInstance

/-- **Theorem `ind:thm:finite` (Part 1)**: for every `k`, `D_k` satisfies every `≤ k`-variable
identity of `Â_2`. -/
theorem counterModel_satisfies_finEquationsLe (k : ℕ) :
    bundled (counterModel k) ∈
      modelsFinEquations
        (finEquationsLe k (finEqTheory addIdempSemiring (HatMirrorWordSemiring 2))) := by
  rw [bundled_localQuotient_eq k (ZVar (max (2 * k) 8)), mem_modelsFinEquations_iff]
  intro e he
  exact satisfiesEquation_localQuotient_of_mem he

/-- **Theorem `ind:thm:finite` (Part 2)**: for every `k` (in particular `k ≥ 1`), `D_k ∉ W_∞`. -/
theorem bundled_counterModel_notMem_varietyWInf (k : ℕ) :
    bundled (counterModel k) ∉ varietyWInf := by
  intro hmem
  set m := max (2 * k) 8
  have hm : 2 ≤ m := by omega
  have hZ : max (4 * k) 16 < Fintype.card (ZVar m) := by rw [ZVar.card_zVar]; omega
  have hdelta : SatisfiesEquation (bundled (LocalQuotient k (ZVar m)))
      (deltaFinEq m).2.1 (deltaFinEq m).2.2 :=
    satisfiesEquation_delta_varietyWInf hm (bundled (counterModel k)) hmem
  have hqk := @satisfiesEquation_qTerm_add_kTerm_of_delta (LocalQuotient k (ZVar m))
    (instAddIdempSemiringLocalQuotient k (ZVar m)) (instStructureLocalQuotient k (ZVar m))
    (instCompatibleLocalQuotient k (ZVar m)) m hdelta
  have hval := hqk ((localCongruence k (ZVar m)).quotMk ∘ PowerQuot.single)
  have hlhs : Term.realize (M := LocalQuotient k (ZVar m))
      ((localCongruence k (ZVar m)).quotMk ∘ PowerQuot.single) (qTerm m) =
      (localCongruence k (ZVar m)).quotMk ((qTerm m).realize PowerQuot.single) :=
    (localCongruence k (ZVar m)).realize_term_quotMk (qTerm m) PowerQuot.single
  have hrhs : Term.realize (M := LocalQuotient k (ZVar m))
      ((localCongruence k (ZVar m)).quotMk ∘ PowerQuot.single) (addTerm (qTerm m) (kTerm m)) =
      (localCongruence k (ZVar m)).quotMk
        ((addTerm (qTerm m) (kTerm m)).realize PowerQuot.single) :=
    (localCongruence k (ZVar m)).realize_term_quotMk (addTerm (qTerm m) (kTerm m)) PowerQuot.single
  have hval' : (localCongruence k (ZVar m)).quotMk ((qTerm m).realize PowerQuot.single) =
      (localCongruence k (ZVar m)).quotMk
        ((addTerm (qTerm m) (kTerm m)).realize PowerQuot.single) :=
    hlhs.symm.trans (hval.trans hrhs)
  rw [realize_addTerm, Congruence.quotMk_eq_iff] at hval'
  exact not_localCongruence_qPow_add_kPow hm hZ hval'

/-- **Theorem `ind:thm:main`**: every equational variety `K` with `W_2 ⊆ K ⊆ W_∞` has infinite
axiomatic rank. -/
theorem hasInfiniteAxiomaticRank_of_between_varietyW_two_varietyWInf
    {K : Set (Bundled.{0} addIdempSemiring.Structure)}
    (hK : IsEquationalVariety K) (hlow : varietyW 2 ⊆ K) (hhigh : K ⊆ varietyWInf) :
    HasInfiniteAxiomaticRank K := by
  rintro ⟨k, E, hEk, hEbasis⟩
  have hE_le : E ⊆ finEquationsLe k (finEqTheory addIdempSemiring (HatMirrorWordSemiring 2)) := by
    intro e he
    refine ⟨?_, hEk e he⟩
    have hhat : bundled (HatMirrorWordSemiring 2) ∈ K :=
      hlow (subset_classHSP _ (Set.mem_singleton _))
    exact mem_finEquationalTheory_iff.mp (hEbasis.1 he) (bundled (HatMirrorWordSemiring 2)) hhat
  have hD_E : bundled (counterModel k) ∈ modelsFinEquations E :=
    modelsFinEquations_anti hE_le (counterModel_satisfies_finEquationsLe k)
  have hD_K : bundled (counterModel k) ∈ K := by
    rw [isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp hK,
      mem_modelsFinEquations_iff]
    intro e he
    exact (hEbasis.2 e he).sound (mem_modelsFinEquations_iff.mp hD_E)
  exact bundled_counterModel_notMem_varietyWInf k (hhigh hD_K)

/-- **Theorem `ind:thm:main` (Nonfinite basability)**: every equational variety `K` with
`W_2 ⊆ K ⊆ W_∞` is nonfinitely based. -/
theorem not_isFinitelyBasedClass_of_between_varietyW_two_varietyWInf
    {K : Set (Bundled.{0} addIdempSemiring.Structure)}
    (hK : IsEquationalVariety K) (hlow : varietyW 2 ⊆ K) (hhigh : K ⊆ varietyWInf) :
    ¬ IsFinitelyBasedClass K :=
  not_isFinitelyBasedClass_of_hasInfiniteAxiomaticRank hK
    (hasInfiniteAxiomaticRank_of_between_varietyW_two_varietyWInf hK hlow hhigh)

/-- For every `n ≥ 2`, `W_2 ⊆ W_n ⊆ W_∞`. -/
theorem varietyW_two_subset_varietyW_subset_varietyWInf {n : ℕ} (hn : 2 ≤ n) :
    varietyW 2 ⊆ varietyW n ∧ varietyW n ⊆ varietyWInf :=
  ⟨varietyW_subset_of_le (by omega) hn, varietyW_le_varietyWInf hn⟩

/-- **Corollary `cor:individual-rank`**: for every `n ≥ 2`, `W_n` has infinite axiomatic rank. -/
theorem hasInfiniteAxiomaticRank_varietyW {n : ℕ} (hn : 2 ≤ n) :
    HasInfiniteAxiomaticRank (varietyW n) := by
  obtain ⟨hlow, hhigh⟩ := varietyW_two_subset_varietyW_subset_varietyWInf hn
  exact hasInfiniteAxiomaticRank_of_between_varietyW_two_varietyWInf
    (isEquationalVariety_varietyW n) hlow hhigh

/-- For every `n ≥ 2`, `W_n` is nonfinitely based. -/
theorem not_isFinitelyBasedClass_varietyW {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsFinitelyBasedClass (varietyW n) :=
  not_isFinitelyBasedClass_of_hasInfiniteAxiomaticRank (isEquationalVariety_varietyW n)
    (hasInfiniteAxiomaticRank_varietyW hn)

/-- **Corollary `cor:adjacent-all-NFB` (Part 1)**: for every `n ≥ 2`, every equational variety in
the adjacent interval `[W_n, W_{n+1}]` has infinite axiomatic rank and is nonfinitely based. -/
theorem interval_adjacent_infiniteRank_not_finitelyBased {n : ℕ} (hn : 2 ≤ n)
    {K : Set (Bundled.{0} addIdempSemiring.Structure)}
    (hK : IsEquationalVariety K) (hlow : varietyW n ⊆ K) (hhigh : K ⊆ varietyW (n + 1)) :
    HasInfiniteAxiomaticRank K ∧ ¬ IsFinitelyBasedClass K := by
  have h2n := (varietyW_two_subset_varietyW_subset_varietyWInf hn).1
  have hn1 := (varietyW_two_subset_varietyW_subset_varietyWInf (by omega : 2 ≤ n + 1)).2
  exact ⟨hasInfiniteAxiomaticRank_of_between_varietyW_two_varietyWInf hK
      (h2n.trans hlow) (hhigh.trans hn1),
    not_isFinitelyBasedClass_of_between_varietyW_two_varietyWInf hK
      (h2n.trans hlow) (hhigh.trans hn1)⟩

/-- **Corollary `cor:adjacent-all-NFB` (Part 2)**: the initial interval `[W_1, W_2]` contains
both a finitely based variety (`W_1`) and a nonfinitely based variety (`W_2`). -/
theorem exists_finitelyBased_and_not_between_varietyW_one_two :
    ∃ K₁ K₂ : Set (Bundled.{0} addIdempSemiring.Structure),
      IsEquationalVariety K₁ ∧ IsEquationalVariety K₂ ∧
      varietyW 1 ⊆ K₁ ∧ K₁ ⊆ varietyW 2 ∧ IsFinitelyBasedClass K₁ ∧
      varietyW 1 ⊆ K₂ ∧ K₂ ⊆ varietyW 2 ∧ ¬ IsFinitelyBasedClass K₂ :=
  ⟨varietyW 1, varietyW 2, isEquationalVariety_varietyW 1, isEquationalVariety_varietyW 2,
    Set.Subset.rfl, varietyW_subset_of_le (by omega) (by omega : 1 ≤ 2),
    isFinitelyBasedClass_varietyW_one,
    varietyW_subset_of_le (by omega) (by omega : 1 ≤ 2), Set.Subset.rfl,
    not_isFinitelyBasedClass_varietyW (by omega : 2 ≤ 2)⟩

/-- Complexity `ρ(m) = min{k ≥ 1 : [Q_m]_{Θ_{k, Z_m}} = [Q_m + K_m]_{Θ_{k, Z_m}}}`. -/
noncomputable def complexityRho (m : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ localCongruence k (ZVar m) (qPow m) (qPow m + kPow m)}

theorem complexityRho_def (m : ℕ) :
    complexityRho m =
      sInf {k : ℕ | 1 ≤ k ∧ localCongruence k (ZVar m) (qPow m) (qPow m + kPow m)} := rfl

private lemma localCongruence_two_mul_add_two {m : ℕ} (hm : 2 ≤ m) :
    localCongruence (2 * m + 2) (ZVar m) (qPow m) (qPow m + kPow m) := by
  let e : addIdempSemiring.FinEquation :=
    ⟨2 * m + 2, (qTerm m).relabel (ZVar.equivFin m),
      (addTerm (qTerm m) (kTerm m)).relabel (ZVar.equivFin m)⟩
  have hsat_b : SatisfiesEquation (bundled (HatMirrorWordSemiring 2)) e.2.1 e.2.2 :=
    satisfiesEquation_delta_varietyWInf hm (bundled (HatMirrorWordSemiring 2))
      (varietyW_le_varietyWInf (by omega : 2 ≤ 2) (subset_classHSP _ (Set.mem_singleton _)))
  have hsat : SatisfiesEquation (HatMirrorWordSemiring 2) e.2.1 e.2.2 :=
    (satisfiesEquation_iff_of_compatible
      (s₁ := @toStructure _ _) (s₂ := inferInstance)).mp hsat_b
  refine Congruence.le_conGen_of_rel ⟨e, ⟨mem_finEqTheory_iff.mpr hsat, le_rfl⟩,
    PowerQuot.single ∘ (ZVar.equivFin m).symm, ?_, ?_⟩
  · dsimp only [e]; rw [Term.realize_relabel]; simp [Function.comp_def, qPow_def]
  · dsimp only [e]; rw [Term.realize_relabel, realize_addTerm]
    simp [Function.comp_def, qPow_def, kPow_def]

/-- **Corollary `ind:cor:complexity` (Upper bound)**: for `m ≥ 2`, `ρ(m) ≤ 2m + 2`. -/
theorem complexityRho_upper {m : ℕ} (hm : 2 ≤ m) : complexityRho m ≤ 2 * m + 2 :=
  Nat.sInf_le ⟨by omega, localCongruence_two_mul_add_two hm⟩

/-- **Corollary `ind:cor:complexity` (Lower bound)**: for `m ≥ 8`, `⌈(m + 1) / 2⌉ ≤ ρ(m)`. -/
theorem complexityRho_lower {m : ℕ} (hm : 8 ≤ m) : (m + 2) / 2 ≤ complexityRho m := by
  have hm2 : 2 ≤ m := by omega
  have hmem : complexityRho m ∈
      {k : ℕ | 1 ≤ k ∧ localCongruence k (ZVar m) (qPow m) (qPow m + kPow m)} :=
    Nat.sInf_mem ⟨2 * m + 2, by omega, localCongruence_two_mul_add_two hm2⟩
  rcases hmem with ⟨_, hloc⟩
  by_contra hlt
  have h4k : max (4 * complexityRho m) 16 < Fintype.card (ZVar m) := by
    rw [ZVar.card_zVar]; omega
  exact not_localCongruence_qPow_add_kPow hm2 h4k hloc

/-- **Corollary `ind:cor:complexity` (Two-sided bounds)**: for `m ≥ 8`,
`⌈(m + 1) / 2⌉ ≤ ρ(m) ≤ 2m + 2`. -/
theorem complexityRho_bounds {m : ℕ} (hm : 8 ≤ m) :
    (m + 2) / 2 ≤ complexityRho m ∧ complexityRho m ≤ 2 * m + 2 :=
  ⟨complexityRho_lower hm, complexityRho_upper (by omega)⟩

/-- **Corollary `ind:cor:complexity` (Divergence)**: `ρ(m) → ∞` as `m → ∞`. -/
theorem tendsto_complexityRho_atTop :
    Filter.Tendsto complexityRho Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨max 8 (2 * b), fun m hm ↦ ?_⟩
  have hm8 : 8 ≤ m := (le_max_left 8 (2 * b)).trans hm
  have hmb : 2 * b ≤ m := (le_max_right 8 (2 * b)).trans hm
  exact le_trans (by omega : b ≤ (m + 2) / 2) (complexityRho_lower hm8)

end Consequences

end Papers.arxiv_2610_23478
