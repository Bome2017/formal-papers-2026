module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Y. Chapovskyi and A. Petravchuk, "A family of maximal subalgebras of the Lie algebra $W_n(K)$",
arXiv:2602.19601 (arXiv:2602.19601v1), https://arxiv.org/abs/2602.19601v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.Derivation.Ideal
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2602_19601.WittAlgebra

import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Solvable Subalgebras of Derivation Lie Algebras and the Makedonskyi–Petravchuk Bound

This module establishes the sharp derived-length bound of Makedonskyi–Petravchuk (2014):
for any field extension $F / K$ of characteristic $0$ and any solvable $K$-Lie subalgebra
$L \le \mathrm{Der}_K(F)$ of finite rank $r = \dim_F(F L)$, the derived length of $L$ satisfies
$\mathrm{dl}(L) \le 2 r$. Localization from $P_n = K[x_1, \dots, x_n]$ to
$R_n = \mathrm{Frac}(P_n)$ gives $\mathrm{dl}(L) \le 2 n$ for every solvable $K$-Lie subalgebra
$L \le W_n(K)$, as well as $\mathrm{dl}(L) \le 2 (n - s)$ when all derivations in $L$ vanish on
$x_0, \dots, x_{s-1}$.

## Main declarations

- `Papers.arxiv_2602_19601.fSpan`, `Papers.arxiv_2602_19601.derRank`: the $F$-span $F \cdot L$
  and its $F$-rank $\dim_F(F \cdot L)$ for $L \le \mathrm{Der}_K(F)$.
- `Papers.arxiv_2602_19601.constIntermediateField`: constant subfield
  $F^S = \{a \in F \mid \forall D \in S,\ D(a) = 0\}$ as an intermediate field of $F / K$.
- `Papers.arxiv_2602_19601.derivedLength_le_two_mul_derRank`: Makedonskyi–Petravchuk bound
  `LieAlgebra.derivedLength K L ≤ 2 * derRank L`.
- `Papers.arxiv_2602_19601.wittLocMap`, `Papers.arxiv_2602_19601.wittLocMap_injective`:
  the injective Lie embedding $W_n(K) \hookrightarrow \mathrm{Der}_K(\mathrm{Frac}(P_n))$.
- `Papers.arxiv_2602_19601.derivedLength_le_two_mul_of_isSolvable_witt`: specialization to
  $L \le W_n(K)$ yielding `LieAlgebra.derivedLength K L ≤ 2 * n`.
- `Papers.arxiv_2602_19601.derivedLength_le_two_mul_sub_of_vanish`: sharpened bound
  `LieAlgebra.derivedLength K L ≤ 2 * (n - s)` when $L$ annihilates the first $s$ variables.

## Source correspondence

- `[MP]` (cited in proof of `th_1` (3), `arXiv:2602.19601v1`):
  `derivedLength_le_two_mul_derRank`, `derivedLength_le_two_mul_of_isSolvable_witt`,
  `derivedLength_le_two_mul_sub_of_vanish`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_19601

section DerivedLengthCommRing

section FixedRing

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- If `derivedLength K L ≤ k`, the `k`-th term of the derived series of `L` vanishes. -/
lemma derivedSeries_eq_bot_of_le_derivedLength {k : ℕ}
    (hk : LieAlgebra.derivedLength K L ≤ k) [LieAlgebra.IsSolvable L] :
    LieAlgebra.derivedSeries K L k = ⊥ := by
  obtain ⟨m, hm⟩ := LieAlgebra.IsSolvable.solvable K L
  have hmem : LieAlgebra.derivedLength K L ∈ {n | LieAlgebra.derivedSeries K L n = ⊥} :=
    Nat.sInf_mem ⟨m, by simpa [LieAlgebra.derivedSeries_def] using hm⟩
  exact eq_bot_iff.mpr ((LieAlgebra.derivedSeriesOfIdeal_antitone ⊤ hk).trans hmem.le)

/-- Characterization of `derivedLength K L ≤ k` via vanishing of `derivedSeries K L k`. -/
lemma derivedLength_le_iff_derivedSeries_eq_bot (k : ℕ) [LieAlgebra.IsSolvable L] :
    LieAlgebra.derivedLength K L ≤ k ↔ LieAlgebra.derivedSeries K L k = ⊥ :=
  ⟨fun hk => derivedSeries_eq_bot_of_le_derivedLength hk, fun hk =>
    Nat.sInf_le (by simpa [LieAlgebra.derivedSeries_def] using hk)⟩

/-- Injective Lie homomorphisms do not increase derived length. -/
lemma derivedLength_le_of_lieHom_injective {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (f : L' →ₗ⁅K⁆ L) (hf : Function.Injective f) [LieAlgebra.IsSolvable L] :
    LieAlgebra.derivedLength K L' ≤ LieAlgebra.derivedLength K L := by
  have : LieAlgebra.IsSolvable L' := hf.lieAlgebra_isSolvable
  rw [derivedLength_le_iff_derivedSeries_eq_bot, eq_bot_iff]; intro x hx
  rw [LieSubmodule.mem_bot]; apply hf; rw [map_zero]
  have hmem : f x ∈ LieAlgebra.derivedSeries K L (LieAlgebra.derivedLength K L) :=
    LieIdeal.derivedSeries_map_le _ (LieIdeal.mem_map hx)
  rwa [derivedSeries_eq_bot_of_le_derivedLength (K := K) (L := L) le_rfl,
    LieSubmodule.mem_bot] at hmem

/-- Surjective Lie homomorphisms do not increase derived length. -/
lemma derivedLength_le_of_lieHom_surjective {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (f : L →ₗ⁅K⁆ L') (hf : Function.Surjective f) [LieAlgebra.IsSolvable L] :
    LieAlgebra.derivedLength K L' ≤ LieAlgebra.derivedLength K L := by
  have : LieAlgebra.IsSolvable L' := hf.lieAlgebra_isSolvable
  rw [derivedLength_le_iff_derivedSeries_eq_bot,
    ← LieIdeal.derivedSeries_map_eq (LieAlgebra.derivedLength K L) hf,
    derivedSeries_eq_bot_of_le_derivedLength (K := K) (L := L) le_rfl, LieIdeal.map_eq_bot_iff]
  exact bot_le

/-- Subadditivity of derived length under an ideal-quotient extension. -/
lemma derivedLength_le_of_ideal_quotient (I : LieIdeal K L)
    [LieAlgebra.IsSolvable I] [LieAlgebra.IsSolvable (L ⧸ I)] :
    LieAlgebra.derivedLength K L ≤
      LieAlgebra.derivedLength K I + LieAlgebra.derivedLength K (L ⧸ I) := by
  have : LieAlgebra.IsSolvable L :=
    LieAlgebra.isSolvable_of_isSolvable_ideal_quotient I inferInstance inferInstance
  rw [derivedLength_le_iff_derivedSeries_eq_bot]
  set b := LieAlgebra.derivedLength K (L ⧸ I); set a := LieAlgebra.derivedLength K I
  have hq : LieAlgebra.derivedSeries K (L ⧸ I) b = ⊥ :=
    derivedSeries_eq_bot_of_le_derivedLength le_rfl
  rw [← LieIdeal.derivedSeries_map_eq b I.surjective_mkQ, LieIdeal.map_eq_bot_iff,
    I.mkQ_ker] at hq
  have ha : LieAlgebra.derivedSeriesOfIdeal K L a I = ⊥ := by
    rw [← LieIdeal.derivedSeries_eq_bot_iff]
    exact derivedSeries_eq_bot_of_le_derivedLength le_rfl
  rw [eq_bot_iff, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_add, ← ha]
  exact LieAlgebra.derivedSeriesOfIdeal_mono hq a

end FixedRing

/-- The derived length over any commutative ring `R` equals the derived length over `ℤ`. -/
lemma derivedLength_eq_int (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    LieAlgebra.derivedLength R L = LieAlgebra.derivedLength ℤ L := by
  rw [LieAlgebra.derivedLength, LieAlgebra.derivedLengthOfIdeal,
    LieAlgebra.derivedLength, LieAlgebra.derivedLengthOfIdeal]
  congr 1; ext k
  have hcoe : ∀ x : L, x ∈ LieAlgebra.derivedSeries R L k ↔ x ∈ LieAlgebra.derivedSeries ℤ L k :=
    Set.ext_iff.mp (LieIdeal.coe_derivedSeries_eq_int (R := R) (L := L) k)
  simp only [Set.mem_ofPred_eq, SetLike.ext_iff, LieSubmodule.mem_bot, hcoe]

private def toZLieHom {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    (f : L₁ →+ L₂) (hlie : ∀ x y : L₁, f ⁅x, y⁆ = ⁅f x, f y⁆) : L₁ →ₗ⁅ℤ⁆ L₂ where
  toFun := f; map_add' := f.map_add; map_smul' _ _ := by simp [map_zsmul]
  map_lie' {x y} := hlie x y

/-- An injective bracket-preserving additive map reflects solvability. -/
lemma isSolvable_of_addMonoidHom_injective {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    (f : L₁ →+ L₂) (hlie : ∀ x y : L₁, f ⁅x, y⁆ = ⁅f x, f y⁆) (hf : Function.Injective f)
    [LieAlgebra.IsSolvable L₂] : LieAlgebra.IsSolvable L₁ :=
  (show Function.Injective (toZLieHom f hlie) from hf).lieAlgebra_isSolvable

/-- An injective bracket-preserving additive map bounds derived length across scalar rings. -/
lemma derivedLength_le_of_addMonoidHom_injective {R₁ R₂ L₁ L₂ : Type*} [CommRing R₁]
    [CommRing R₂] [LieRing L₁] [LieRing L₂] [LieAlgebra R₁ L₁] [LieAlgebra R₂ L₂]
    (f : L₁ →+ L₂) (hlie : ∀ x y : L₁, f ⁅x, y⁆ = ⁅f x, f y⁆) (hf : Function.Injective f)
    [LieAlgebra.IsSolvable L₂] :
    LieAlgebra.derivedLength R₁ L₁ ≤ LieAlgebra.derivedLength R₂ L₂ := by
  rw [derivedLength_eq_int R₁ L₁, derivedLength_eq_int R₂ L₂]
  exact derivedLength_le_of_lieHom_injective (toZLieHom f hlie) hf

/-- A surjective bracket-preserving additive map preserves solvability. -/
lemma isSolvable_of_addMonoidHom_surjective {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    (f : L₁ →+ L₂) (hlie : ∀ x y : L₁, f ⁅x, y⁆ = ⁅f x, f y⁆) (hf : Function.Surjective f)
    [LieAlgebra.IsSolvable L₁] : LieAlgebra.IsSolvable L₂ :=
  (show Function.Surjective (toZLieHom f hlie) from hf).lieAlgebra_isSolvable

/-- A surjective bracket-preserving additive map bounds derived length across scalar rings. -/
lemma derivedLength_le_of_addMonoidHom_surjective {R₁ R₂ L₁ L₂ : Type*} [CommRing R₁]
    [CommRing R₂] [LieRing L₁] [LieRing L₂] [LieAlgebra R₁ L₁] [LieAlgebra R₂ L₂]
    (f : L₁ →+ L₂) (hlie : ∀ x y : L₁, f ⁅x, y⁆ = ⁅f x, f y⁆) (hf : Function.Surjective f)
    [LieAlgebra.IsSolvable L₁] :
    LieAlgebra.derivedLength R₂ L₂ ≤ LieAlgebra.derivedLength R₁ L₁ := by
  rw [derivedLength_eq_int R₁ L₁, derivedLength_eq_int R₂ L₂]
  exact derivedLength_le_of_lieHom_surjective (toZLieHom f hlie) hf

end DerivedLengthCommRing

section DerivedLengthField

/-- The derived length of a finite-dimensional solvable Lie algebra over a field is bounded by
its dimension. -/
lemma derivedLength_le_finrank_of_isSolvable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsSolvable L] [Module.Finite K L] :
    LieAlgebra.derivedLength K L ≤ Module.finrank K L := by
  suffices h : ∀ (m : ℕ) (L : Type _) [LieRing L] [LieAlgebra K L] [LieAlgebra.IsSolvable L]
      [Module.Finite K L], Module.finrank K L ≤ m → LieAlgebra.derivedLength K L ≤ m from
    h (Module.finrank K L) L le_rfl
  intro m; induction m with
  | zero =>
    intro L _ _ _ _ hm
    have : Subsingleton L := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hm)
    exact ((LieAlgebra.derivedLength_zero (⊤ : LieIdeal K L)).mpr (Subsingleton.elim _ _)).le
  | succ m ih =>
    intro L _ _ _ _ hm; by_cases hsub : Subsingleton L
    · have h0 : LieAlgebra.derivedLength K L = 0 :=
        (LieAlgebra.derivedLength_zero (⊤ : LieIdeal K L)).mpr (Subsingleton.elim _ _)
      omega
    · rw [not_subsingleton_iff_nontrivial] at hsub
      let I : LieIdeal K L := LieAlgebra.derivedSeries K L 1
      have hfin_lt : Module.finrank K I < Module.finrank K L := by
        rw [← finrank_top K L]
        exact Submodule.finrank_lt_finrank_of_lt (LieAlgebra.derivedSeries_lt_top_of_solvable K L)
      have hI_le : LieAlgebra.derivedLength K I ≤ m := ih I (by omega)
      have : LieAlgebra.IsSolvable (L ⧸ I) := I.surjective_mkQ.lieAlgebra_isSolvable
      have hq_le : LieAlgebra.derivedLength K (L ⧸ I) ≤ 1 := by
        rw [derivedLength_le_iff_derivedSeries_eq_bot,
          ← LieIdeal.derivedSeries_map_eq 1 I.surjective_mkQ, LieIdeal.map_eq_bot_iff, I.mkQ_ker]
      exact (derivedLength_le_of_ideal_quotient I).trans (by omega)

end DerivedLengthField

section LieTheoremAction

/-- If an algebraically-closed characteristic-zero solvable Lie algebra `H` acts on a
finite-dimensional `A`-vector space `W` of dimension at most `k`, then `derivedSeries A H k`
acts trivially on `W`. -/
lemma lie_eq_zero_of_mem_derivedSeries {A H W : Type*} [Field A] [IsAlgClosed A] [CharZero A]
    [LieRing H] [LieAlgebra A H] [LieAlgebra.IsSolvable H] [AddCommGroup W] [Module A W]
    [Module.Finite A W] [LieRingModule H W] [LieModule A H W] :
    ∀ k : ℕ, Module.finrank A W ≤ k →
      ∀ z ∈ LieAlgebra.derivedSeries A H k, ∀ w : W, ⁅z, w⁆ = 0 := by
  intro k; induction k generalizing W with
  | zero =>
    intro hk _ _ w
    have : Subsingleton W := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    exact Subsingleton.elim _ _
  | succ k ih =>
    intro hk z hz w; by_cases hsub : Subsingleton W
    · exact Subsingleton.elim _ _
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨χ, _⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable A H W
      obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace W χ)
      have hv_ne : v ≠ 0 := by simpa [LieModule.mem_weightSpace] using hv0
      have hv_wt : ∀ x : H, ⁅x, v⁆ = χ x • v := (LieModule.mem_weightSpace (χ : H → A) v).mp hv
      let U : LieSubmodule A H W :=
        { toSubmodule := Submodule.span A {v}
          lie_mem := fun {x _} hy => by
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
            rw [lie_smul, hv_wt x, smul_smul]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v) }
      have hU_kill : ∀ z₁ ∈ LieAlgebra.derivedSeries A H 1, ∀ u ∈ U, ⁅z₁, u⁆ = 0 := by
        intro z₁ hz₁ u hu; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [lie_smul]; suffices ⁅z₁, v⁆ = 0 by rw [this, smul_zero]
        have hz_span : z₁ ∈ Submodule.span A {⁅x, y⁆ | (x : H) (y : H)} := by
          rwa [← LieAlgebra.coe_derivedSeries_one_eq]
        refine Submodule.span_induction ?_ (zero_lie v)
          (fun _ _ _ _ ha hb => by rw [add_lie, ha, hb, add_zero])
          (fun _ _ _ ha => by rw [smul_lie, ha, smul_zero]) hz_span
        rintro _ ⟨x, y, rfl⟩
        rw [lie_lie, hv_wt y, hv_wt x, lie_smul, lie_smul, hv_wt x, hv_wt y,
          smul_smul, smul_smul, mul_comm (χ x) (χ y), sub_self]
      have hfinU : Module.finrank A (U : Submodule A W) = 1 := finrank_span_singleton hv_ne
      by_cases hk0 : k = 0
      · subst hk0
        have hUW : (U : Submodule A W) = ⊤ := Submodule.eq_top_of_finrank_eq
          (by have : 0 < Module.finrank A W := Module.finrank_pos; omega)
        exact hU_kill z hz w (by change w ∈ (U : Submodule A W); rw [hUW]; trivial)
      · have hfinQ : Module.finrank A (W ⧸ U) ≤ k := by
          have hq := (U : Submodule A W).finrank_quotient_add_finrank
          change Module.finrank A (W ⧸ U) + Module.finrank A (U : Submodule A W) =
            Module.finrank A W at hq; omega
        have hmap_le : ∀ z₀ ∈ LieAlgebra.derivedSeries A H k, ∀ w₀ : W, ⁅z₀, w₀⁆ ∈ U :=
          fun z₀ hz₀ w₀ => LieSubmodule.Quotient.mk_eq_zero'.mp
            (ih (W := W ⧸ U) hfinQ z₀ hz₀ (LieSubmodule.Quotient.mk w₀))
        have hz_span : z ∈ Submodule.span A
            {⁅a, b⁆ | (a ∈ LieAlgebra.derivedSeries A H k)
              (b ∈ LieAlgebra.derivedSeries A H k)} := by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
          simpa [LieAlgebra.derivedSeries_def] using hz
        refine Submodule.span_induction ?_ (zero_lie w)
          (fun _ _ _ _ ha hb => by rw [add_lie, ha, hb, add_zero])
          (fun _ _ _ ha => by rw [smul_lie, ha, smul_zero]) hz_span
        rintro _ ⟨a, ha, b, hb, rfl⟩
        have ha1 := LieAlgebra.derivedSeriesOfIdeal_antitone ⊤ (Nat.pos_of_ne_zero hk0) ha
        have hb1 := LieAlgebra.derivedSeriesOfIdeal_antitone ⊤ (Nat.pos_of_ne_zero hk0) hb
        rw [lie_lie, hU_kill a ha1 _ (hmap_le b hb w), hU_kill b hb1 _ (hmap_le a ha w), sub_zero]

end LieTheoremAction

section MakedonskyiPetravchuk

open scoped TensorProduct

section GeneralField

private lemma sum_der_apply {R A M ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M]
    (s : Finset ι) (F : ι → Derivation R A M) (a : A) : (∑ i ∈ s, F i) a = ∑ i ∈ s, F i a := by
  simpa only [LinearMap.sum_apply, Derivation.coeFn_coe] using
    congrFun (congrArg (fun g : A →ₗ[R] M => (g : A → M)) (Derivation.coe_sum_linearMap s F)) a

private lemma charZero_of_ringHom {A B : Type*} [Semiring A] [CharZero A]
    [Semiring B] (f : A →+* B) (hf : Function.Injective f) : CharZero B :=
  ⟨fun _ _ h => Nat.cast_injective (hf (by simpa only [map_natCast] using h))⟩

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The $F$-subspace $F \cdot L \subseteq \mathrm{Der}_K(F)$ spanned by a $K$-Lie subalgebra
$L \le \mathrm{Der}_K(F)$. -/
def fSpan (L : LieSubalgebra K (Derivation K F F)) : Submodule F (Derivation K F F) :=
  Submodule.span F (L : Set (Derivation K F F))

/-- Definitional unfolding of `fSpan`. -/
lemma fSpan_def (L : LieSubalgebra K (Derivation K F F)) :
    fSpan L = Submodule.span F (L : Set (Derivation K F F)) := by rw [fSpan]

/-- The $F$-rank $\dim_F(F \cdot L)$ of a $K$-Lie subalgebra $L \le \mathrm{Der}_K(F)$. -/
noncomputable def derRank (L : LieSubalgebra K (Derivation K F F)) : ℕ :=
  Module.finrank F (fSpan L)

/-- Definitional unfolding of `derRank`. -/
lemma derRank_def (L : LieSubalgebra K (Derivation K F F)) :
    derRank L = Module.finrank F (fSpan L) := by rw [derRank]

lemma fSpan_mono {L₁ L₂ : LieSubalgebra K (Derivation K F F)} (h : L₁ ≤ L₂) :
    fSpan L₁ ≤ fSpan L₂ := Submodule.span_mono (SetLike.coe_subset_coe.mpr h)

lemma derRank_le_of_le {L₁ L₂ : LieSubalgebra K (Derivation K F F)}
    [Module.Finite F (fSpan L₂)] (h : L₁ ≤ L₂) : derRank L₁ ≤ derRank L₂ :=
  Submodule.finrank_mono (fSpan_mono h)

lemma val_eq_zero_of_derRank_eq_zero {L : LieSubalgebra K (Derivation K F F)}
    [Module.Finite F (fSpan L)] (hr : derRank L = 0) {D : Derivation K F F} (hD : D ∈ L) :
    D = 0 := by
  rw [derRank_def, Module.finrank_zero_iff] at hr
  exact congrArg Subtype.val (@Subsingleton.elim (fSpan L) hr ⟨D, Submodule.subset_span hD⟩ 0)

/-- Constant subfield $F^S = \{a \in F \mid \forall D \in S,\ D(a) = 0\}$ as an intermediate
field between $K$ and $F$. -/
def constIntermediateField (S : LieSubalgebra K (Derivation K F F)) : IntermediateField K F where
  carrier := {a : F | ∀ D ∈ S, D a = 0}
  add_mem' {a b} ha hb D hD := by rw [map_add, ha D hD, hb D hD, add_zero]
  mul_mem' {a b} ha hb D hD := by
    rw [D.leibniz, ha D hD, hb D hD, smul_zero, smul_zero, add_zero]
  zero_mem' D _ := map_zero D; one_mem' D _ := D.map_one_eq_zero
  algebraMap_mem' c D _ := D.map_algebraMap c
  inv_mem' {a} ha D hD := by
    by_cases ha0 : a = 0
    · subst ha0; rw [inv_zero, map_zero]
    · have h1 : D (a * a⁻¹) = 0 := by rw [mul_inv_cancel₀ ha0, D.map_one_eq_zero]
      rw [D.leibniz, ha D hD, smul_zero, add_zero, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left ha0

@[simp]
lemma mem_constIntermediateField {S : LieSubalgebra K (Derivation K F F)} {a : F} :
    a ∈ constIntermediateField S ↔ ∀ D ∈ S, D a = 0 := by rw [constIntermediateField]; rfl

/-- Definitional characterization of the carrier of `constIntermediateField`. -/
lemma constIntermediateField_def (S : LieSubalgebra K (Derivation K F F)) :
    (constIntermediateField S : Set F) = {a : F | ∀ D ∈ S, D a = 0} := by
  ext a; exact mem_constIntermediateField

/-- View a $K$-derivation $D \in \mathrm{Der}_K(F)$ vanishing on an intermediate field $F_0$
as an $F_0$-derivation in $\mathrm{Der}_{F_0}(F)$. -/
def toF0Derivation (F₀ : IntermediateField K F) (D : Derivation K F F)
    (hD : ∀ c ∈ F₀, D c = 0) : Derivation F₀ F F where
  toFun := D; map_add' := D.map_add; map_one_eq_zero' := D.map_one_eq_zero; leibniz' := D.leibniz
  map_smul' c x := by
    have hc : D (algebraMap F₀ F c) = 0 := hD c c.2
    rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
      RingHom.id_apply]

@[simp]
lemma toF0Derivation_apply (F₀ : IntermediateField K F) (D : Derivation K F F)
    (hD : ∀ c ∈ F₀, D c = 0) (x : F) : toF0Derivation F₀ D hD x = D x := by
  dsimp [toF0Derivation]

/-- Definitional unfolding of `toF0Derivation` as a function `F → F`. -/
lemma toF0Derivation_def (F₀ : IntermediateField K F) (D : Derivation K F F)
    (hD : ∀ c ∈ F₀, D c = 0) : (toF0Derivation F₀ D hD : F → F) = D := by
  funext x; rw [toF0Derivation_apply]

/-- An `F₀`-linear derivation `D : Derivation F₀ F F` restricts to a `Derivation K F F`. -/
def derivRestrictScalars (F₀ : IntermediateField K F) (D : Derivation F₀ F F) :
    Derivation K F F where
  toFun := D; map_add' := D.map_add; map_one_eq_zero' := D.map_one_eq_zero; leibniz' := D.leibniz
  map_smul' c x := by
    rw [← IsScalarTower.algebraMap_smul F₀ c x, D.map_smul, IsScalarTower.algebraMap_smul,
      RingHom.id_apply]

@[simp]
lemma derivRestrictScalars_apply (F₀ : IntermediateField K F) (D : Derivation F₀ F F) (x : F) :
    derivRestrictScalars F₀ D x = D x := by dsimp [derivRestrictScalars]

/-- Definitional unfolding of `derivRestrictScalars` as a function `F → F`. -/
lemma derivRestrictScalars_def (F₀ : IntermediateField K F) (D : Derivation F₀ F F) :
    (derivRestrictScalars F₀ D : F → F) = D := by
  funext x; rw [derivRestrictScalars_apply]

/-- `derivRestrictScalars` packaged as an `F`-linear map. -/
def derivRestrictScalarsLinear (F₀ : IntermediateField K F) :
    Derivation F₀ F F →ₗ[F] Derivation K F F where
  toFun := derivRestrictScalars F₀
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

@[simp]
lemma derivRestrictScalarsLinear_apply (F₀ : IntermediateField K F) (D : Derivation F₀ F F) :
    derivRestrictScalarsLinear F₀ D = derivRestrictScalars F₀ D := by
  dsimp [derivRestrictScalarsLinear]

lemma derivRestrictScalars_injective (F₀ : IntermediateField K F) :
    Function.Injective (derivRestrictScalars F₀ : Derivation F₀ F F → Derivation K F F) :=
  fun _ _ h => Derivation.ext fun x => congrArg (fun D : Derivation K F F => D x) h

/-- Restrict a $K$-derivation preserving $F_0 = F^S$ to a derivation of $F_0$. -/
def restrictToConstField (S : LieSubalgebra K (Derivation K F F)) (D : Derivation K F F)
    (hD : ∀ c ∈ constIntermediateField S, D c ∈ constIntermediateField S) :
    Derivation K (constIntermediateField S) (constIntermediateField S) where
  toFun c := ⟨D c.1, hD c.1 c.2⟩; map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  map_add' c₁ c₂ := Subtype.ext (D.map_add c₁.1 c₂.1)
  map_smul' r c := Subtype.ext (D.map_smul r c.1)
  leibniz' c₁ c₂ := Subtype.ext (D.leibniz c₁.1 c₂.1)

@[simp]
lemma coe_restrictToConstField_apply (S : LieSubalgebra K (Derivation K F F))
    (D : Derivation K F F)
    (hD : ∀ c ∈ constIntermediateField S, D c ∈ constIntermediateField S)
    (c : constIntermediateField S) : (restrictToConstField S D hD c : F) = D c := by
  dsimp [restrictToConstField]

/-- Definitional unfolding of `restrictToConstField` on underlying field elements. -/
lemma restrictToConstField_def (S : LieSubalgebra K (Derivation K F F)) (D : Derivation K F F)
    (hD : ∀ c ∈ constIntermediateField S, D c ∈ constIntermediateField S)
    (c : constIntermediateField S) : (restrictToConstField S D hD c : F) = D c := by
  rw [coe_restrictToConstField_apply]

/-- If $S$ is an ideal of $L \le \mathrm{Der}_K(F)$, every $D \in L$ leaves $F^S$ invariant. -/
lemma apply_mem_constIntermediateField_of_ideal {L : LieSubalgebra K (Derivation K F F)}
    (S : LieIdeal K L) {D : L} {c : F}
    (hc : c ∈ constIntermediateField (S.toLieSubalgebra.map L.incl)) :
    (D : Derivation K F F) c ∈ constIntermediateField (S.toLieSubalgebra.map L.incl) := by
  rw [mem_constIntermediateField] at hc ⊢; rintro E ⟨E', hE', rfl⟩
  have hcE : (E' : Derivation K F F) c = 0 := hc _ ⟨E', hE', rfl⟩
  have h0 : ⁅(D : Derivation K F F), (E' : Derivation K F F)⁆ c = 0 :=
    hc _ ⟨⁅D, E'⁆, S.lie_mem hE', rfl⟩
  rw [Derivation.commutator_apply, hcE, map_zero, zero_sub, neg_eq_zero] at h0; exact h0

/-- Restriction homomorphism $L \to \mathrm{Der}_K(F^S)$ for an ideal $S \trianglelefteq L$. -/
def restrictToConstHom (L : LieSubalgebra K (Derivation K F F)) (S : LieIdeal K L) :
    L →ₗ⁅K⁆ Derivation K (constIntermediateField (S.toLieSubalgebra.map L.incl))
      (constIntermediateField (S.toLieSubalgebra.map L.incl)) where
  toFun D := restrictToConstField (S.toLieSubalgebra.map L.incl) D.1 fun _ hc =>
    apply_mem_constIntermediateField_of_ideal S hc
  map_add' _ _ := by ext c; simp
  map_smul' _ _ := by ext c; simp
  map_lie' {_ _} := by ext c; simp [Derivation.commutator_apply]

@[simp]
lemma coe_restrictToConstHom_apply (L : LieSubalgebra K (Derivation K F F)) (S : LieIdeal K L)
    (D : L) (c : constIntermediateField (S.toLieSubalgebra.map L.incl)) :
    (restrictToConstHom L S D c : F) = (D : Derivation K F F) c := by
  dsimp [restrictToConstHom]; simp

end GeneralField

section BaseFieldExtension

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

section WithVanish

variable (L : LieSubalgebra K (Derivation K F F)) (F₀ : IntermediateField K F)
  (hvanish : ∀ D ∈ L, ∀ c ∈ F₀, (D : Derivation K F F) c = 0)

private def toF0Deriv (D : L) : Derivation F₀ F F := toF0Derivation F₀ D.1 (hvanish D.1 D.2)
private lemma toF0Deriv_apply (D : L) (x : F) :
    toF0Deriv L F₀ hvanish D x = (D : Derivation K F F) x := by dsimp [toF0Deriv]; simp
private lemma toF0Deriv_add (D₁ D₂ : L) :
    toF0Deriv L F₀ hvanish (D₁ + D₂) =
      toF0Deriv L F₀ hvanish D₁ + toF0Deriv L F₀ hvanish D₂ := by
  ext x; simp [toF0Deriv_apply]
private lemma toF0Deriv_smul (r : K) (D : L) :
    toF0Deriv L F₀ hvanish (r • D) = algebraMap K F₀ r • toF0Deriv L F₀ hvanish D := by
  ext x; rw [toF0Deriv_apply]
  change (r • (D : Derivation K F F)) x = (algebraMap K F₀ r • toF0Deriv L F₀ hvanish D) x
  rw [_root_.smul_apply, _root_.smul_apply, Algebra.smul_def, Algebra.smul_def,
    IsScalarTower.algebraMap_apply K F₀ F, toF0Deriv_apply]
private lemma toF0Deriv_lie (D₁ D₂ : L) :
    toF0Deriv L F₀ hvanish ⁅D₁, D₂⁆ =
      ⁅toF0Deriv L F₀ hvanish D₁, toF0Deriv L F₀ hvanish D₂⁆ := by
  ext x; simp [Derivation.commutator_apply, toF0Deriv_apply]
private lemma toF0Deriv_injective : Function.Injective (toF0Deriv L F₀ hvanish) :=
  fun _ _ h => Subtype.ext <| Derivation.ext fun x =>
    by simpa [toF0Deriv_apply] using congrArg (fun E : Derivation F₀ F F => E x) h

/-- Extend scalars of a Lie subalgebra `L ≤ Derivation K F F` vanishing on `F₀` to the
`F₀`-Lie subalgebra `span_{F₀}(L) ≤ Derivation F₀ F F`. -/
def extendBaseSubalgebra : LieSubalgebra F₀ (Derivation F₀ F F) where
  toSubmodule := Submodule.span F₀ (Set.range (toF0Deriv L F₀ hvanish))
  lie_mem' {x y} hx hy := by
    refine Submodule.span_induction (p := fun a _ =>
        ∀ b ∈ Submodule.span F₀ (Set.range (toF0Deriv L F₀ hvanish)),
          ⁅a, b⁆ ∈ Submodule.span F₀ (Set.range (toF0Deriv L F₀ hvanish)))
      ?_ (fun _ _ => by rw [zero_lie]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb b h => by rw [add_lie]; exact Submodule.add_mem _ (ha b h) (hb b h))
      (fun r _ _ ha b h => by rw [smul_lie]; exact Submodule.smul_mem _ r (ha b h)) hx y hy
    rintro _ ⟨D₁, rfl⟩ b hb
    refine Submodule.span_induction ?_ (by rw [lie_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hb₁ hb₂ => by rw [lie_add]; exact Submodule.add_mem _ hb₁ hb₂)
      (fun r _ _ hb₁ => by rw [lie_smul]; exact Submodule.smul_mem _ r hb₁) hb
    rintro _ ⟨D₂, rfl⟩; rw [← toF0Deriv_lie]; exact Submodule.subset_span ⟨⁅D₁, D₂⁆, rfl⟩

private def extendBaseLinK : F₀ ⊗[K] L →ₗ[K] Derivation F₀ F F :=
  TensorProduct.lift
    { toFun := fun c =>
        { toFun := fun D => c • toF0Deriv L F₀ hvanish D
          map_add' := fun D₁ D₂ => by rw [toF0Deriv_add, smul_add]
          map_smul' := fun r D => by
            rw [toF0Deriv_smul, ← mul_smul, mul_comm, mul_smul, RingHom.id_apply]
            ext x; simp [Algebra.smul_def] }
      map_add' := fun _ _ => by ext D x; simp [add_smul]
      map_smul' := fun _ _ => by ext D x; simp [Algebra.smul_def, mul_assoc] }
private lemma extendBaseLinK_tmul (c : F₀) (D : L) :
    extendBaseLinK L F₀ hvanish (c ⊗ₜ[K] D) = c • toF0Deriv L F₀ hvanish D := by
  simp [extendBaseLinK]
private lemma extendBaseLinK_smul (c : F₀) (x : F₀ ⊗[K] L) :
    extendBaseLinK L F₀ hvanish (c • x) = c • extendBaseLinK L F₀ hvanish x := by
  refine x.inductionOn (fun _ _ => ?_)
    (fun _ _ ha hb => by rw [smul_add, map_add, map_add, smul_add, ha, hb])
  rw [TensorProduct.smul_tmul', smul_eq_mul, extendBaseLinK_tmul, extendBaseLinK_tmul, mul_smul]
private lemma extendBaseLinK_lie (x y : F₀ ⊗[K] L) :
    extendBaseLinK L F₀ hvanish ⁅x, y⁆ =
      ⁅extendBaseLinK L F₀ hvanish x, extendBaseLinK L F₀ hvanish y⁆ := by
  refine x.inductionOn (fun c₁ D₁ => ?_)
    (fun _ _ ha hb => by rw [add_lie, map_add, map_add, add_lie, ha, hb])
  refine y.inductionOn (fun c₂ D₂ => ?_)
    (fun _ _ ha hb => by rw [lie_add, map_add, map_add, lie_add, ha, hb])
  rw [LieAlgebra.ExtendScalars.bracket_tmul, extendBaseLinK_tmul, extendBaseLinK_tmul,
    extendBaseLinK_tmul, smul_lie, lie_smul, mul_smul, toF0Deriv_lie]
private lemma extendBaseLinK_mem (x : F₀ ⊗[K] L) :
    extendBaseLinK L F₀ hvanish x ∈ extendBaseSubalgebra L F₀ hvanish := by
  refine x.inductionOn (fun c D => ?_)
    (fun _ _ ha hb => by rw [map_add]; exact (extendBaseSubalgebra L F₀ hvanish).add_mem ha hb)
  rw [extendBaseLinK_tmul]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨D, rfl⟩)

/-- Surjective `F₀`-Lie homomorphism from `F₀ ⊗[K] L` onto `extendBaseSubalgebra L F₀ hvanish`. -/
def extendBaseHom : F₀ ⊗[K] L →ₗ⁅F₀⁆ extendBaseSubalgebra L F₀ hvanish where
  toFun x := ⟨extendBaseLinK L F₀ hvanish x, extendBaseLinK_mem L F₀ hvanish x⟩
  map_add' x y := Subtype.ext ((extendBaseLinK L F₀ hvanish).map_add x y)
  map_smul' c x := Subtype.ext (extendBaseLinK_smul L F₀ hvanish c x)
  map_lie' {x y} := Subtype.ext (extendBaseLinK_lie L F₀ hvanish x y)

lemma extendBaseHom_surjective : Function.Surjective (extendBaseHom L F₀ hvanish) := by
  rintro ⟨y, hy⟩; change y ∈ Submodule.span F₀ (Set.range (toF0Deriv L F₀ hvanish)) at hy
  refine Submodule.span_induction (p := fun z hz =>
      ∃ x : F₀ ⊗[K] L, extendBaseHom L F₀ hvanish x = ⟨z, hz⟩) ?_ ⟨0, map_zero _⟩ ?_ ?_ hy
  · rintro _ ⟨D, rfl⟩; refine ⟨1 ⊗ₜ[K] D, Subtype.ext ?_⟩
    change extendBaseLinK L F₀ hvanish (1 ⊗ₜ[K] D) = _; rw [extendBaseLinK_tmul, one_smul]
  · rintro z₁ z₂ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    exact ⟨x₁ + x₂, Subtype.ext <| (map_add (extendBaseLinK L F₀ hvanish) x₁ x₂).trans
      (congrArg₂ (· + ·) (congrArg Subtype.val hx₁) (congrArg Subtype.val hx₂))⟩
  · rintro c z _ ⟨x, hx⟩
    exact ⟨c • x, Subtype.ext <| (extendBaseLinK_smul L F₀ hvanish c x).trans
      (congrArg (c • ·) (congrArg Subtype.val hx))⟩

lemma isSolvable_extendBaseSubalgebra [LieAlgebra.IsSolvable L] :
    LieAlgebra.IsSolvable (extendBaseSubalgebra L F₀ hvanish) :=
  (extendBaseHom_surjective L F₀ hvanish).lieAlgebra_isSolvable

lemma derivedLength_le_extendBaseSubalgebra [LieAlgebra.IsSolvable L] :
    LieAlgebra.derivedLength K L ≤
      LieAlgebra.derivedLength F₀ (extendBaseSubalgebra L F₀ hvanish) := by
  have : LieAlgebra.IsSolvable (extendBaseSubalgebra L F₀ hvanish) :=
    isSolvable_extendBaseSubalgebra L F₀ hvanish
  let f : L →+ extendBaseSubalgebra L F₀ hvanish :=
    { toFun := fun D => ⟨toF0Deriv L F₀ hvanish D, Submodule.subset_span ⟨D, rfl⟩⟩
      map_zero' := Subtype.ext (by ext x; simp [toF0Deriv_apply])
      map_add' := fun D₁ D₂ => Subtype.ext (toF0Deriv_add L F₀ hvanish D₁ D₂) }
  exact derivedLength_le_of_addMonoidHom_injective f
    (fun x y => Subtype.ext (toF0Deriv_lie L F₀ hvanish x y))
    (fun _ _ h => toF0Deriv_injective L F₀ hvanish (congrArg Subtype.val h))

private noncomputable def fSpanExtendEquiv :
    fSpan (extendBaseSubalgebra L F₀ hvanish) ≃ₗ[F] fSpan L :=
  have hmap : (fSpan (extendBaseSubalgebra L F₀ hvanish)).map (derivRestrictScalarsLinear F₀) =
      fSpan L := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, fSpan_def, Submodule.span_le]; intro E hE
      change E ∈ Submodule.span F₀ (Set.range (toF0Deriv L F₀ hvanish)) at hE
      refine Submodule.span_induction (p := fun E _ =>
          derivRestrictScalarsLinear F₀ E ∈ fSpan L) ?_
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by
          have hsmul : derivRestrictScalarsLinear F₀ (c • a) =
              (c : F) • derivRestrictScalarsLinear F₀ a := by ext x; simp [Algebra.smul_def]
          change derivRestrictScalarsLinear F₀ (c • a) ∈ fSpan L
          rw [hsmul]; exact Submodule.smul_mem _ (c : F) ha) hE
      rintro _ ⟨D, rfl⟩
      rw [show derivRestrictScalarsLinear F₀ (toF0Deriv L F₀ hvanish D) = (D : Derivation K F F)
        by ext x; simp [toF0Deriv_apply], fSpan_def]
      exact Submodule.subset_span D.2
    · rw [fSpan_def, Submodule.span_le]; intro D hD
      refine ⟨toF0Deriv L F₀ hvanish ⟨D, hD⟩, ?_, by ext x; simp [toF0Deriv_apply]⟩
      rw [fSpan_def]; exact Submodule.subset_span (Submodule.subset_span ⟨⟨D, hD⟩, rfl⟩)
  LinearEquiv.ofBijective
    (((derivRestrictScalarsLinear F₀).domRestrict
      (fSpan (extendBaseSubalgebra L F₀ hvanish))).codRestrict (fSpan L) fun ⟨E, hE⟩ => by
      rw [← hmap]; exact ⟨E, hE, rfl⟩)
    ⟨fun _ _ h => Subtype.ext (derivRestrictScalars_injective F₀ (congrArg Subtype.val h)),
     fun ⟨_, hD⟩ => by
      rw [← hmap] at hD; obtain ⟨E, hE, hED⟩ := hD; exact ⟨⟨E, hE⟩, Subtype.ext hED⟩⟩

lemma finite_fSpan_extendBaseSubalgebra [Module.Finite F (fSpan L)] :
    Module.Finite F (fSpan (extendBaseSubalgebra L F₀ hvanish)) :=
  Module.Finite.equiv (fSpanExtendEquiv L F₀ hvanish).symm

lemma derRank_extendBaseSubalgebra :
    derRank (extendBaseSubalgebra L F₀ hvanish) = derRank L := by
  rw [derRank_def, derRank_def]; exact (fSpanExtendEquiv L F₀ hvanish).finrank_eq

end WithVanish

lemma constIntermediateField_extendBaseSubalgebra (L : LieSubalgebra K (Derivation K F F)) :
    ∀ a : F,
      (∀ E ∈ extendBaseSubalgebra L (constIntermediateField L)
        fun _ hD _ hc => (mem_constIntermediateField.mp hc) _ hD, E a = 0) →
      ∃ c : constIntermediateField L, algebraMap (constIntermediateField L) F c = a := by
  intro a ha; refine ⟨⟨a, mem_constIntermediateField.mpr fun D hD => ?_⟩, rfl⟩
  have hmem := Submodule.subset_span (R := constIntermediateField L)
    (s := Set.range (toF0Deriv L (constIntermediateField L)
      fun _ hD _ hc => (mem_constIntermediateField.mp hc) _ hD)) ⟨⟨D, hD⟩, rfl⟩
  simpa [toF0Deriv_apply] using ha _ hmem

end BaseFieldExtension

section MinimalLengthLemmas

variable {K' F : Type*} [Field K'] [Field F] [Algebra K' F]

private lemma finite_span_and_finrank_le {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    {s : Set V} {N : ℕ} (hbound : ∀ t : Finset V, (t : Set V) ⊆ s → t.card ≤ N) :
    Module.Finite E (Submodule.span E s) ∧ Module.finrank E (Submodule.span E s) ≤ N := by
  classical
  have hs_fin : s.Finite := by
    by_contra hinf
    obtain ⟨t, ht_sub, _⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have := hbound t ht_sub; omega
  let ts := hs_fin.toFinset
  have hsp : Submodule.span E s = Submodule.span E (ts : Set V) := by rw [hs_fin.coe_toFinset]
  refine ⟨by rw [hsp]; exact Module.Finite.span_of_finite E (Finset.finite_toSet ts), ?_⟩
  rw [hsp]
  exact ((finrank_span_le_card (ts : Set V)).trans (by simp)).trans
    (hbound ts fun _ hx => hs_fin.mem_toFinset.mp hx)

private lemma eq_zero_of_minimal_support {m : ℕ} {P : (Fin m → F) → Prop}
    (hscale : ∀ (c : F) (g : Fin m → F), P g → P (fun i => c * g i))
    (hstep : ∀ g : Fin m → F, ∀ i₀, g i₀ = 1 → P g →
      ∃ g' : Fin m → F, P g' ∧ (∀ i, g i = 0 → g' i = 0) ∧ g' i₀ = 0 ∧ ∃ i₁, g' i₁ ≠ 0)
    {f : Fin m → F} (hf : P f) : ∀ i : Fin m, f i = 0 := by
  classical
  suffices h : ∀ n : ℕ, ∀ g : Fin m → F,
      (Finset.univ.filter fun i : Fin m => g i ≠ 0).card ≤ n → P g → ∀ i, g i = 0 from
    h m f ((Finset.card_filter_le _ _).trans (Finset.card_fin m).le) hf
  intro n; induction n with
  | zero =>
    intro g hcard _ i; by_contra hi
    have hpos : 0 < (Finset.univ.filter fun j : Fin m => g j ≠ 0).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    omega
  | succ n ih =>
    intro g hcard hg; by_contra hne; push Not at hne; obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨g', hg'P, hg'0, hg'i₀, i₁, hi₁⟩ := hstep (fun i => (g i₀)⁻¹ * g i) i₀
      (inv_mul_cancel₀ hi₀) (hscale (g i₀)⁻¹ g hg)
    have hsub : (Finset.univ.filter fun i : Fin m => g' i ≠ 0) ⊆
        (Finset.univ.filter fun i : Fin m => g i ≠ 0).erase i₀ := by
      intro i hi; rw [Finset.mem_filter] at hi
      refine Finset.mem_erase.mpr ⟨fun he => hi.2 (he ▸ hg'i₀),
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hgi =>
          hi.2 (hg'0 i (by rw [hgi, mul_zero]))⟩⟩
    have hcard' := (Finset.card_le_card hsub).trans_lt
      (Nat.lt_of_lt_of_le (Finset.card_erase_lt_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩)) hcard)
    exact hi₁ (ih g' (Nat.lt_succ_iff.mp hcard') hg'P i₁)

/-- If `ρ (u i)` are `F₀`-linearly independent in `Derivation K' F₀ F₀`, then no nontrivial
`F`-linear combination `∑ f i * u i` can vanish on `F₀`. -/
lemma eq_zero_of_sum_mul_eq_zero_on_constField
    {Ltilde : LieSubalgebra K' (Derivation K' F F)} (A : LieIdeal K' Ltilde)
    {m : ℕ} {u : Fin m → Ltilde}
    (hu : LinearIndependent (constIntermediateField (A.toLieSubalgebra.map Ltilde.incl))
      (fun i => restrictToConstHom Ltilde A (u i)))
    {f : Fin m → F}
    (hf : ∀ x : constIntermediateField (A.toLieSubalgebra.map Ltilde.incl),
      ∑ i : Fin m, f i * (u i : Derivation K' F F) x = 0) : ∀ i : Fin m, f i = 0 := by
  classical
  let F₀ := constIntermediateField (A.toLieSubalgebra.map Ltilde.incl)
  let ρ := restrictToConstHom Ltilde A
  refine eq_zero_of_minimal_support (P := fun g : Fin m → F =>
      ∀ x : F₀, ∑ i : Fin m, g i * (u i : Derivation K' F F) x = 0)
    (fun c g hg x => calc ∑ i, (c * g i) * (u i : Derivation K' F F) x
      _ = c * ∑ i, g i * (u i : Derivation K' F F) x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hg x, mul_zero]) ?_ hf
  intro g i₀ hg0 hg
  by_cases hall : ∀ i : Fin m, g i ∈ F₀
  · let c : Fin m → F₀ := fun i => ⟨g i, hall i⟩
    have hlin : ∑ i : Fin m, c i • ρ (u i) = 0 := by
      ext x; rw [zero_apply]; change algebraMap F₀ F ((∑ i : Fin m, c i • ρ (u i)) x) = 0
      rw [sum_der_apply, map_sum]
      have hcongr : ∑ i : Fin m, (c i : F) * (ρ (u i) x : F) =
          ∑ i : Fin m, g i * (u i : Derivation K' F F) x :=
        Finset.sum_congr rfl fun i _ => by simp [c, ρ]
      simpa only [_root_.smul_apply, smul_eq_mul, map_mul, IntermediateField.algebraMap_apply,
        hcongr] using hg x
    have hc0 := Fintype.linearIndependent_iff.mp hu c hlin i₀
    exact (one_ne_zero (by rw [← hg0]; exact congrArg Subtype.val hc0)).elim
  · push Not at hall; obtain ⟨i₁, hi₁⟩ := hall
    have hex : ∃ E ∈ A, (E : Derivation K' F F) (g i₁) ≠ 0 := by
      by_contra hnone; push Not at hnone; apply hi₁; rw [mem_constIntermediateField]
      rintro E ⟨E', hE', rfl⟩; exact hnone E' hE'
    obtain ⟨E, hEA, hE_ne⟩ := hex
    refine ⟨fun i => (E : Derivation K' F F) (g i), ?_,
      fun i h => by dsimp; rw [h, map_zero],
      by dsimp; rw [hg0, (E : Derivation K' F F).map_one_eq_zero], i₁, hE_ne⟩
    intro x; have hE_eq := congrArg (E : Derivation K' F F) (hg x)
    rw [map_zero, map_sum] at hE_eq
    have hkill : ∀ i : Fin m, (E : Derivation K' F F) ((u i : Derivation K' F F) x) = 0 := by
      intro i; have hx_mem := mem_constIntermediateField.mp x.2
      have hEx : (E : Derivation K' F F) x = 0 := hx_mem _ ⟨E, hEA, rfl⟩
      have hbr0 : ⁅(E : Derivation K' F F), (u i : Derivation K' F F)⁆ x = 0 :=
        hx_mem _ ⟨⁅E, u i⁆, by rw [← lie_skew]; exact A.neg_mem (A.lie_mem hEA), rfl⟩
      rw [Derivation.commutator_apply, hEx, map_zero, sub_zero] at hbr0; exact hbr0
    rw [← hE_eq]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [(E : Derivation K' F F).leibniz, hkill i, smul_zero, zero_add, smul_eq_mul, mul_comm]

/-- Lifting `F₀`-linearly independent restrictions in `Ltilde` together with `F`-linearly
independent elements of `ker ρ` yields an `F`-linearly independent family in
`Derivation K' F F`. -/
lemma linearIndependent_elim_of_restrictToConstHom
    {Ltilde : LieSubalgebra K' (Derivation K' F F)} (A : LieIdeal K' Ltilde)
    {m d : ℕ} {u : Fin m → Ltilde}
    (hu : LinearIndependent (constIntermediateField (A.toLieSubalgebra.map Ltilde.incl))
      (fun i => restrictToConstHom Ltilde A (u i)))
    {v : Fin d → (restrictToConstHom Ltilde A).ker}
    (hv : LinearIndependent F (fun j => ((v j : Ltilde) : Derivation K' F F))) :
    LinearIndependent F
      (Sum.elim (fun i => (u i : Derivation K' F F))
        (fun j => ((v j : Ltilde) : Derivation K' F F))) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : ∑ i : Fin m, c (Sum.inl i) • (u i : Derivation K' F F) +
      ∑ j : Fin d, c (Sum.inr j) • ((v j : Ltilde) : Derivation K' F F) = 0 := by
    simpa [Fintype.sum_sum_type] using hc
  have hval : ∀ x : constIntermediateField (A.toLieSubalgebra.map Ltilde.incl),
      ∑ i : Fin m, c (Sum.inl i) * (u i : Derivation K' F F) x = 0 := by
    intro x; have hx := congrArg (fun D : Derivation K' F F => D x) hsum
    rw [zero_apply, _root_.add_apply, sum_der_apply, sum_der_apply] at hx
    have hv0 : ∀ j : Fin d, ((v j : Ltilde) : Derivation K' F F) x = 0 := fun j => by
      have hj : restrictToConstHom Ltilde A (v j : Ltilde) = 0 := (v j).2
      simpa using congrArg (fun D => (D x : F)) hj
    simpa [_root_.smul_apply, smul_eq_mul, hv0] using hx
  have hc_inl := eq_zero_of_sum_mul_eq_zero_on_constField A hu hval
  have hc_inr := Fintype.linearIndependent_iff.mp hv (fun j => c (Sum.inr j))
    (by simpa [hc_inl] using hsum)
  rintro (i | j); exacts [hc_inl i, hc_inr j]

/-- For `Ltilde` of finite `F`-rank and ideal `A`, the restriction
`M := (restrictToConstHom Ltilde A).range` has finite `F₀`-rank and satisfies
`derRank M + derRank L₀Sub ≤ derRank Ltilde`. -/
lemma finite_and_derRank_range_add_ker_le
    {Ltilde : LieSubalgebra K' (Derivation K' F F)} (A : LieIdeal K' Ltilde)
    [Module.Finite F (fSpan Ltilde)] :
    Module.Finite (constIntermediateField (A.toLieSubalgebra.map Ltilde.incl))
        (fSpan (restrictToConstHom Ltilde A).range) ∧
      derRank (restrictToConstHom Ltilde A).range +
        derRank ((restrictToConstHom Ltilde A).ker.toLieSubalgebra.map Ltilde.incl) ≤
        derRank Ltilde := by
  classical
  let F₀ := constIntermediateField (A.toLieSubalgebra.map Ltilde.incl)
  let ρ := restrictToConstHom Ltilde A
  let L₀Sub : LieSubalgebra K' (Derivation K' F F) := ρ.ker.toLieSubalgebra.map Ltilde.incl
  have hL₀_le : L₀Sub ≤ Ltilde := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have : Module.Finite F (fSpan L₀Sub) :=
    Module.Finite.of_injective (Submodule.inclusion (fSpan_mono hL₀_le))
      (Submodule.inclusion_injective _)
  obtain ⟨B₀, hB₀_sub, hB₀_span, hB₀_li⟩ :=
    exists_linearIndependent F (L₀Sub : Set (Derivation K' F F))
  have hB₀_fin : B₀.Finite := by
    by_contra hinf
    obtain ⟨t, ht_sub, _⟩ := Set.Infinite.exists_subset_card_eq hinf (derRank L₀Sub + 1)
    have hli_t : LinearIndependent F (fun x : t =>
        (⟨x.1, Submodule.subset_span (hB₀_sub (ht_sub x.2))⟩ : fSpan L₀Sub)) :=
      LinearIndependent.of_comp (fSpan L₀Sub).subtype
        (hB₀_li.comp (fun x : t => ⟨x.1, ht_sub x.2⟩) fun _ _ h => Subtype.ext (Subtype.mk.inj h))
    have hle := hli_t.fintype_card_le_finrank
    rw [Fintype.card_coe, ← derRank_def] at hle; omega
  let t₀ := hB₀_fin.toFinset
  have ht₀_card : derRank L₀Sub ≤ t₀.card := by
    rw [derRank_def, fSpan_def, ← hB₀_span, ← hB₀_fin.coe_toFinset]
    exact (finrank_span_le_card (t₀ : Set (Derivation K' F F))).trans (by simp)
  let eB₀ := t₀.equivFin
  have hv_mem : ∀ j : Fin t₀.card, (eB₀.symm j).1 ∈ L₀Sub :=
    fun j => hB₀_sub (hB₀_fin.mem_toFinset.mp (eB₀.symm j).2)
  let v : Fin t₀.card → ρ.ker := fun j =>
    ⟨⟨(eB₀.symm j).1, hL₀_le (hv_mem j)⟩, by
      obtain ⟨x, hx, hxeq⟩ := hv_mem j
      exact (Subtype.ext hxeq.symm : (⟨(eB₀.symm j).1, hL₀_le (hv_mem j)⟩ : Ltilde) = x) ▸ hx⟩
  have hv_li : LinearIndependent F (fun j => ((v j : Ltilde) : Derivation K' F F)) :=
    (hB₀_li.comp (fun x : t₀ => ⟨x.1, hB₀_fin.mem_toFinset.mp x.2⟩)
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)).comp eB₀.symm eB₀.symm.injective
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent F₀ (ρ.range : Set (Derivation K' F₀ F₀))
  have hbound0 : ∀ t : Finset (Derivation K' F₀ F₀), (t : Set (Derivation K' F₀ F₀)) ⊆ s →
      t.card + t₀.card ≤ derRank Ltilde := by
    intro t ht; let et := t.equivFin
    have hu_mem : ∀ i : Fin t.card, (et.symm i).1 ∈ ρ.range := fun i => hs_sub (ht (et.symm i).2)
    let u : Fin t.card → Ltilde := fun i => Classical.choose (hu_mem i)
    have hu_li : LinearIndependent F₀ (fun i => ρ (u i)) := by
      have hli_eq : (fun i => ρ (u i)) = (fun i => ((et.symm i : t) : Derivation K' F₀ F₀)) :=
        funext fun i => Classical.choose_spec (hu_mem i)
      rw [hli_eq]
      exact (hs_li.comp (fun x : t => ⟨x.1, ht x.2⟩)
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)).comp et.symm et.symm.injective
    have hcomb_sub : LinearIndependent F
        (fun k : Fin t.card ⊕ Fin t₀.card =>
          (⟨Sum.elim (fun i => (u i : Derivation K' F F))
              (fun j => ((v j : Ltilde) : Derivation K' F F)) k,
            Submodule.subset_span (by cases k with
              | inl i => exact (u i).2 | inr j => exact (v j : Ltilde).2)⟩ : fSpan Ltilde)) :=
      LinearIndependent.of_comp (fSpan Ltilde).subtype
        (linearIndependent_elim_of_restrictToConstHom A hu_li hv_li)
    simpa [Fintype.card_sum, derRank_def] using hcomb_sub.fintype_card_le_finrank
  have ht₀_le : t₀.card ≤ derRank Ltilde := by simpa using hbound0 ∅ (by simp)
  have hfin_rank := finite_span_and_finrank_le (E := F₀) (s := s) (N := derRank Ltilde - t₀.card)
    fun t ht => by have := hbound0 t ht; omega
  rw [hs_span, ← fSpan_def, ← derRank_def] at hfin_rank
  have hrank_range : derRank ρ.range ≤ derRank Ltilde - t₀.card := hfin_rank.2
  exact ⟨hfin_rank.1, by change derRank ρ.range + derRank L₀Sub ≤ derRank Ltilde; omega⟩

/-- If `C ≤ Derivation K' F F` commutes with `A` and the constant field of `A` is `K'`, then any
`K'`-linearly independent family in `C` is `F`-linearly independent. -/
lemma linearIndependent_F_of_linearIndependent_K'_of_comm
    {C : LieSubalgebra K' (Derivation K' F F)} {A : Set (Derivation K' F F)}
    (hcomm : ∀ D ∈ C, ∀ E ∈ A, ⁅E, D⁆ = 0)
    (hconst : ∀ a : F, (∀ E ∈ A, E a = 0) → ∃ c : K', algebraMap K' F c = a)
    {m : ℕ} {u : Fin m → C}
    (hu : LinearIndependent K' (fun i => (u i : Derivation K' F F))) :
    LinearIndependent F (fun i => (u i : Derivation K' F F)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro f hf
  refine eq_zero_of_minimal_support (P := fun g : Fin m → F =>
      ∑ i : Fin m, g i • (u i : Derivation K' F F) = 0)
    (fun c g hg => calc ∑ i, (c * g i) • (u i : Derivation K' F F)
      _ = c • ∑ i, g i • (u i : Derivation K' F F) := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
      _ = 0 := by rw [hg, smul_zero]) ?_ hf
  intro g i₀ hg0 hsum
  by_cases hall : ∀ i : Fin m, ∃ c : K', algebraMap K' F c = g i
  · choose c hc using hall
    have hc_sum : ∑ i : Fin m, c i • (u i : Derivation K' F F) = 0 := by
      rw [← hsum]; exact Finset.sum_congr rfl fun i _ => by rw [← hc i, algebraMap_smul]
    have hc0 := Fintype.linearIndependent_iff.mp hu c hc_sum i₀
    exact (one_ne_zero (by rw [← hg0, ← hc i₀, hc0, map_zero])).elim
  · push Not at hall; obtain ⟨i₁, hi₁⟩ := hall
    have hex : ∃ E ∈ A, E (g i₁) ≠ 0 := by
      by_contra hnone; push Not at hnone; obtain ⟨c, hc⟩ := hconst _ hnone; exact hi₁ c hc
    obtain ⟨E, hEA, hE_ne⟩ := hex
    refine ⟨fun i => E (g i), ?_, fun i h => by dsimp; rw [h, map_zero],
      by dsimp; rw [hg0, E.map_one_eq_zero], i₁, hE_ne⟩
    have hbr0 : ⁅E, ∑ i : Fin m, g i • (u i : Derivation K' F F)⁆ = 0 := by rw [hsum, lie_zero]
    rw [← hbr0, lie_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ext x
    rw [Derivation.commutator_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      smul_eq_mul, _root_.smul_apply, smul_eq_mul, E.leibniz, smul_eq_mul]
    have hEc : ⁅E, (u i : Derivation K' F F)⁆ x = 0 := by rw [hcomm _ (u i).2 E hEA, zero_apply]
    rw [Derivation.commutator_apply] at hEc; rw [sub_eq_zero.mp hEc]; ring

/-- If `C ≤ Derivation K' F F` commutes with `A`, `F^A = K'`, and `fSpan C` is
finite-dimensional over `F`, then `C` is finite-dimensional over `K'` with
`Module.finrank K' C ≤ derRank C`. -/
lemma finite_and_finrank_le_derRank_of_comm
    {C : LieSubalgebra K' (Derivation K' F F)} {A : Set (Derivation K' F F)}
    (hcomm : ∀ D ∈ C, ∀ E ∈ A, ⁅E, D⁆ = 0)
    (hconst : ∀ a : F, (∀ E ∈ A, E a = 0) → ∃ c : K', algebraMap K' F c = a)
    [Module.Finite F (fSpan C)] :
    Module.Finite K' C ∧ Module.finrank K' C ≤ derRank C := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K' (C : Set (Derivation K' F F))
  have hbound : ∀ t : Finset (Derivation K' F F), (t : Set (Derivation K' F F)) ⊆ s →
      t.card ≤ derRank C := by
    intro t ht; let et := t.equivFin
    let u : Fin t.card → C := fun i => ⟨(et.symm i).1, hs_sub (ht (et.symm i).2)⟩
    have hu_li : LinearIndependent K' (fun i => (u i : Derivation K' F F)) :=
      (hs_li.comp (fun x : t => ⟨x.1, ht x.2⟩)
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)).comp et.symm et.symm.injective
    have hli_F : LinearIndependent F (fun i => (u i : Derivation K' F F)) :=
      linearIndependent_F_of_linearIndependent_K'_of_comm hcomm hconst hu_li
    let uSub : Fin t.card → fSpan C :=
      fun i => ⟨(u i : Derivation K' F F), Submodule.subset_span (u i).2⟩
    have hcomp : ((fSpan C).subtype ∘ uSub) = fun i => (u i : Derivation K' F F) := rfl
    have hli_sub : LinearIndependent F uSub :=
      LinearIndependent.of_comp (fSpan C).subtype (v := uSub) (by rwa [hcomp])
    simpa [derRank_def] using hli_sub.fintype_card_le_finrank
  have hC_eq : C.toSubmodule = Submodule.span K' s :=
    le_antisymm (fun _ hx => hs_span ▸ Submodule.subset_span hx) (Submodule.span_le.mpr hs_sub)
  have ⟨hfin, hrank⟩ := finite_span_and_finrank_le (E := K') hbound
  exact ⟨by change Module.Finite K' C.toSubmodule; rw [hC_eq]; exact hfin,
    by change Module.finrank K' C.toSubmodule ≤ derRank C; rw [hC_eq]; exact hrank⟩

end MinimalLengthLemmas

section MainTheorem

private def idealMapEquiv {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (L' : LieSubalgebra K L) (I : LieIdeal K L') :
    I ≃ₗ⁅K⁆ I.toLieSubalgebra.map L'.incl where
  toFun x := ⟨(x : L), x.1, x.2, rfl⟩
  invFun y :=
    let hy : (y : L) ∈ L' := by obtain ⟨x, _, hxeq⟩ := y.2; exact hxeq ▸ x.2
    ⟨⟨y.1, hy⟩, by
      obtain ⟨x, hx, hxeq⟩ := y.2
      exact (Subtype.ext hxeq.symm : (⟨y.1, hy⟩ : L') = x) ▸ hx⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; map_lie' {_ _} := rfl

private lemma derivedLength_le_two_mul_of_ker_top
    {K' F : Type*} [Field K'] [CharZero K'] [Field F] [Algebra K' F]
    (Ltilde : LieSubalgebra K' (Derivation K' F F)) [LieAlgebra.IsSolvable Ltilde]
    [Module.Finite F (fSpan Ltilde)] {r : ℕ} (hr : derRank Ltilde ≤ r)
    (A : LieIdeal K' Ltilde) [IsLieAbelian A]
    (hconst_A : ∀ a : F, (∀ E ∈ (A.toLieSubalgebra.map Ltilde.incl : Set (Derivation K' F F)),
      E a = 0) → ∃ c : K', algebraMap K' F c = a) :
    LieAlgebra.derivedLength K' Ltilde ≤ 2 * r := by
  let ASub : LieSubalgebra K' (Derivation K' F F) := A.toLieSubalgebra.map Ltilde.incl
  let C : LieIdeal K' Ltilde :=
    { carrier := {D : Ltilde | ∀ a ∈ A, ⁅D, a⁆ = 0},
      add_mem' := fun {D₁ D₂} h₁ h₂ a ha => by rw [add_lie, h₁ a ha, h₂ a ha, add_zero],
      zero_mem' := fun a _ => zero_lie a,
      smul_mem' := fun c {D} hD a ha => by rw [smul_lie, hD a ha, smul_zero],
      lie_mem := fun {x D} hD a ha => by
        have hjac : ⁅x, ⁅D, a⁆⁆ = ⁅⁅x, D⁆, a⁆ + ⁅D, ⁅x, a⁆⁆ := leibniz_lie x D a
        rw [hD a ha, lie_zero, hD _ (A.lie_mem ha), add_zero] at hjac; exact hjac.symm }
  let CSub : LieSubalgebra K' (Derivation K' F F) := C.toLieSubalgebra.map Ltilde.incl
  have hC_le : CSub ≤ Ltilde := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have : Module.Finite F (fSpan CSub) :=
    Module.Finite.of_injective (Submodule.inclusion (fSpan_mono hC_le))
      (Submodule.inclusion_injective _)
  have hcomm_CA : ∀ D ∈ CSub, ∀ E ∈ (ASub : Set (Derivation K' F F)), ⁅E, D⁆ = 0 := by
    rintro _ ⟨D, hD, rfl⟩ _ ⟨a, ha, rfl⟩
    have h0' : ⁅(D : Derivation K' F F), (a : Derivation K' F F)⁆ = 0 :=
      congrArg Subtype.val (hD a ha)
    change ⁅(a : Derivation K' F F), (D : Derivation K' F F)⁆ = 0; rw [← lie_skew, h0', neg_zero]
  have ⟨hCSub_fin, hCSub_rank⟩ := finite_and_finrank_le_derRank_of_comm hcomm_CA hconst_A
  let eC := idealMapEquiv Ltilde C
  have : Module.Finite K' C := Module.Finite.equiv eC.toLinearEquiv.symm
  have hC_finrank : Module.finrank K' C ≤ r := by
    have h1 : Module.finrank K' C = Module.finrank K' CSub := eC.toLinearEquiv.finrank_eq
    have h2 : derRank CSub ≤ r := (derRank_le_of_le hC_le).trans hr
    omega
  have hA_le_C : A ≤ C := fun a ha b hb => by
    change ⁅(⟨a, ha⟩ : A), (⟨b, hb⟩ : A)⁆.1 = 0; rw [trivial_lie_zero]; rfl
  have : Module.Finite K' A :=
    Module.Finite.of_injective (Submodule.inclusion hA_le_C) (Submodule.inclusion_injective _)
  have hA_finrank : Module.finrank K' A ≤ r := (Submodule.finrank_mono hA_le_C).trans hC_finrank
  have hC_dl : LieAlgebra.derivedLength K' C ≤ r :=
    derivedLength_le_finrank_of_isSolvable.trans hC_finrank
  let B := AlgebraicClosure K'
  have hBA_finrank : Module.finrank B (B ⊗[K'] A) ≤ r := by
    rw [Module.finrank_baseChange]; exact hA_finrank
  have hseries_le_C : LieAlgebra.derivedSeries K' Ltilde r ≤ C := by
    intro D hD a ha
    have hz : (1 : B) ⊗ₜ[K'] D ∈ LieAlgebra.derivedSeries B (B ⊗[K'] Ltilde) r := by
      rw [LieAlgebra.derivedSeries_baseChange]; exact LieSubmodule.tmul_mem_baseChange_of_mem 1 hD
    have hkill := lie_eq_zero_of_mem_derivedSeries r hBA_finrank ((1 : B) ⊗ₜ[K'] D) hz
      ((1 : B) ⊗ₜ[K'] (⟨a, ha⟩ : A))
    rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one] at hkill
    exact congrArg Subtype.val
      ((Module.FaithfullyFlat.one_tmul_eq_zero_iff K' A (A := B) ⁅D, (⟨a, ha⟩ : A)⁆).mp hkill)
  have : LieAlgebra.IsSolvable (Ltilde ⧸ C) := C.surjective_mkQ.lieAlgebra_isSolvable
  have hQ_dl : LieAlgebra.derivedLength K' (Ltilde ⧸ C) ≤ r := by
    rwa [derivedLength_le_iff_derivedSeries_eq_bot,
      ← LieIdeal.derivedSeries_map_eq r C.surjective_mkQ, LieIdeal.map_eq_bot_iff, C.mkQ_ker]
  exact (derivedLength_le_of_ideal_quotient C).trans (by omega)

private lemma derivedLength_le_two_mul_derRank_same_univ.{v} :
    ∀ r : ℕ, ∀ {K F : Type v} [Field K] [CharZero K] [Field F] [Algebra K F]
      (L : LieSubalgebra K (Derivation K F F)) [LieAlgebra.IsSolvable L]
      [Module.Finite F (fSpan L)],
      derRank L ≤ r → LieAlgebra.derivedLength K L ≤ 2 * r := by
  intro r; induction r using Nat.strongRecOn with
  | ind r ih =>
    intro K F _ _ _ _ L _ _ hr; by_cases hr0 : derRank L = 0
    · have h0 : LieAlgebra.derivedLength K L = 0 :=
        (LieAlgebra.derivedLength_zero (⊤ : LieIdeal K L)).mpr
          (eq_bot_iff.mpr fun D _ => Subtype.ext (val_eq_zero_of_derRank_eq_zero hr0 D.2))
      omega
    · let K' := constIntermediateField L
      have : CharZero K' := charZero_of_ringHom (algebraMap K K') (algebraMap K K').injective
      have hvanishL : ∀ D ∈ L, ∀ c ∈ K', (D : Derivation K F F) c = 0 :=
        fun _ hD _ hc => (mem_constIntermediateField.mp hc) _ hD
      let Ltilde := extendBaseSubalgebra L K' hvanishL
      have : LieAlgebra.IsSolvable Ltilde := isSolvable_extendBaseSubalgebra L K' hvanishL
      have hdl_le := derivedLength_le_extendBaseSubalgebra L K' hvanishL
      have : Module.Finite F (fSpan Ltilde) := finite_fSpan_extendBaseSubalgebra L K' hvanishL
      have hr_tilde : derRank Ltilde = derRank L := derRank_extendBaseSubalgebra L K' hvanishL
      have hLtilde_ne : (⊤ : LieIdeal K' Ltilde) ≠ ⊥ := by
        intro hbot; apply hr0; rw [← hr_tilde, derRank_def]
        have hsp0 : fSpan Ltilde = ⊥ := by
          rw [fSpan_def, eq_bot_iff, Submodule.span_le]; intro D hD
          have hmem : (⟨D, hD⟩ : Ltilde) ∈ (⊥ : LieIdeal K' Ltilde) := hbot ▸ trivial
          rw [LieSubmodule.mem_bot] at hmem; exact congrArg Subtype.val hmem
        rw [hsp0, finrank_bot]
      let A : LieIdeal K' Ltilde := LieAlgebra.derivedAbelianOfIdeal (⊤ : LieIdeal K' Ltilde)
      have hA_ne : A ≠ ⊥ := by rwa [ne_eq, LieAlgebra.abelian_of_solvable_ideal_eq_bot_iff]
      have : IsLieAbelian A := LieAlgebra.abelian_derivedAbelianOfIdeal (⊤ : LieIdeal K' Ltilde)
      let F₀ := constIntermediateField (A.toLieSubalgebra.map Ltilde.incl)
      have : CharZero F₀ := charZero_of_ringHom (algebraMap K' F₀) (algebraMap K' F₀).injective
      let ρ := restrictToConstHom Ltilde A; let L₀ := ρ.ker
      let L₀Sub : LieSubalgebra K' (Derivation K' F F) := L₀.toLieSubalgebra.map Ltilde.incl
      let d := derRank L₀Sub
      have hL₀_le : L₀Sub ≤ Ltilde := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have : Module.Finite F (fSpan L₀Sub) :=
        Module.Finite.of_injective (Submodule.inclusion (fSpan_mono hL₀_le))
          (Submodule.inclusion_injective _)
      have hd_le_r : d ≤ r := (derRank_le_of_le hL₀_le).trans (hr_tilde ▸ hr)
      have hA_le_L₀ : A ≤ L₀ := fun a ha => by
        change ρ a = 0; ext c; exact (mem_constIntermediateField.mp c.2) _ ⟨a, ha, rfl⟩
      have hd_pos : 1 ≤ d := by
        by_contra hd0; apply hA_ne; rw [eq_bot_iff]; intro a ha; rw [LieSubmodule.mem_bot]
        exact Subtype.ext
          (val_eq_zero_of_derRank_eq_zero (L := L₀Sub) (by omega) ⟨a, hA_le_L₀ ha, rfl⟩)
      have hstep3 := finite_and_derRank_range_add_ker_le A; let M := ρ.range
      have : Module.Finite F₀ (fSpan M) := hstep3.1
      have hrank_sum : derRank M + d ≤ derRank Ltilde := hstep3.2
      by_cases hdr : d < r
      · have hM_dl : LieAlgebra.derivedLength K' M ≤ 2 * (r - d) :=
          ih (r - d) (by omega) M (by omega)
        have : LieAlgebra.IsSolvable (Ltilde ⧸ L₀) := L₀.surjective_mkQ.lieAlgebra_isSolvable
        have hQ_dl : LieAlgebra.derivedLength K' (Ltilde ⧸ L₀) ≤ 2 * (r - d) :=
          (derivedLength_le_of_lieHom_injective (ρ.quotKerEquivRange : Ltilde ⧸ L₀ →ₗ⁅K'⁆ M)
            ρ.quotKerEquivRange.injective).trans hM_dl
        have hvanishL₀ : ∀ D ∈ L₀Sub, ∀ c ∈ F₀, (D : Derivation K' F F) c = 0 := by
          rintro _ ⟨x, hx, rfl⟩ c hc
          exact congrArg Subtype.val (congrArg (fun E => E ⟨c, hc⟩) (hx : ρ x = 0))
        let L₀tilde := extendBaseSubalgebra L₀Sub F₀ hvanishL₀
        let eL₀ := idealMapEquiv Ltilde L₀
        have : LieAlgebra.IsSolvable L₀Sub :=
          (EquivLike.injective eL₀.symm).lieAlgebra_isSolvable
        have : LieAlgebra.IsSolvable L₀tilde := isSolvable_extendBaseSubalgebra L₀Sub F₀ hvanishL₀
        have : Module.Finite F (fSpan L₀tilde) :=
          finite_fSpan_extendBaseSubalgebra L₀Sub F₀ hvanishL₀
        have hL₀tilde_dl : LieAlgebra.derivedLength F₀ L₀tilde ≤ 2 * d :=
          ih d hdr L₀tilde (derRank_extendBaseSubalgebra L₀Sub F₀ hvanishL₀).le
        have hL₀_dl : LieAlgebra.derivedLength K' L₀ ≤ 2 * d :=
          (derivedLength_le_of_lieHom_injective eL₀.toLieHom (EquivLike.injective eL₀)).trans
            ((derivedLength_le_extendBaseSubalgebra L₀Sub F₀ hvanishL₀).trans hL₀tilde_dl)
        exact hdl_le.trans ((derivedLength_le_of_ideal_quotient L₀).trans (by omega))
      · have hM_rank0 : derRank M = 0 := by omega
        have hL₀_top : L₀ = ⊤ := eq_top_iff.mpr fun x _ =>
          val_eq_zero_of_derRank_eq_zero hM_rank0 ⟨x, rfl⟩
        have hconst_A : ∀ a : F,
            (∀ E ∈ (A.toLieSubalgebra.map Ltilde.incl : Set (Derivation K' F F)), E a = 0) →
            ∃ c : K', algebraMap K' F c = a := fun a ha =>
          constIntermediateField_extendBaseSubalgebra L a fun D hD =>
            congrArg Subtype.val (congrArg
              (fun E => E ⟨a, mem_constIntermediateField.mpr fun E hE => ha E hE⟩)
              (hL₀_top ▸ trivial : (⟨D, hD⟩ : Ltilde) ∈ L₀))
        exact hdl_le.trans
          (derivedLength_le_two_mul_of_ker_top Ltilde (hr_tilde ▸ hr) A hconst_A)

/-- **Makedonskyi–Petravchuk bound**: if $F/K$ is a field extension with $\mathrm{char}(K) = 0$
and $L \le \mathrm{Der}_K(F)$ is a solvable $K$-Lie subalgebra whose $F$-span $F \cdot L$ is
finite-dimensional over $F$, then $\mathrm{dl}(L) \le 2 \dim_F(F \cdot L)$. -/
theorem derivedLength_le_two_mul_derRank {K F : Type*} [Field K] [CharZero K]
    [Field F] [Algebra K F] (L : LieSubalgebra K (Derivation K F F))
    [LieAlgebra.IsSolvable L] [Module.Finite F (fSpan L)] :
    LieAlgebra.derivedLength K L ≤ 2 * derRank L := by
  let K₀ : IntermediateField K F := ⊥
  have : CharZero K₀ := charZero_of_ringHom (algebraMap K K₀) (algebraMap K K₀).injective
  have hvanish : ∀ D ∈ L, ∀ c ∈ K₀, (D : Derivation K F F) c = 0 := fun D _ _ hc => by
    obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.mp hc; exact D.map_algebraMap k
  let L₀ := extendBaseSubalgebra L K₀ hvanish
  have : LieAlgebra.IsSolvable L₀ := isSolvable_extendBaseSubalgebra L K₀ hvanish
  have : Module.Finite F (fSpan L₀) := finite_fSpan_extendBaseSubalgebra L K₀ hvanish
  have hdl := derivedLength_le_extendBaseSubalgebra L K₀ hvanish
  have hrank : derRank L₀ = derRank L := derRank_extendBaseSubalgebra L K₀ hvanish
  exact hdl.trans ((derivedLength_le_two_mul_derRank_same_univ (derRank L₀) L₀ le_rfl).trans
    (by omega))

end MainTheorem

section WittSpecialization

open MvPolynomial

/-- Localization embedding $W_n(K) \hookrightarrow \mathrm{Der}_K(\mathrm{Frac}(P_n))$. -/
noncomputable def wittLocMap (K : Type*) (n : ℕ) [Field K] :
    Witt K n →ₗ⁅K⁆ Derivation K (FractionRing (Poly K n)) (FractionRing (Poly K n)) where
  toFun D := D.localization (nonZeroDivisors (Poly K n)) (FractionRing (Poly K n))
  map_add' D₁ D₂ := Derivation.localization_add _ _ D₁ D₂
  map_smul' c D := Derivation.localization_smul_of_tower _ _ c D
  map_lie' {D₁ D₂} := Derivation.localization_lie _ _ D₁ D₂

/-- Definitional unfolding of `wittLocMap`. -/
lemma wittLocMap_def (K : Type*) (n : ℕ) [Field K] (D : Witt K n) :
    wittLocMap K n D =
      D.localization (nonZeroDivisors (Poly K n)) (FractionRing (Poly K n)) := by
  rw [wittLocMap]; rfl

@[simp]
lemma wittLocMap_algebraMap {K : Type*} {n : ℕ} [Field K] (D : Witt K n) (p : Poly K n) :
    wittLocMap K n D (algebraMap (Poly K n) (FractionRing (Poly K n)) p) =
      algebraMap (Poly K n) (FractionRing (Poly K n)) (D p) := by
  rw [wittLocMap_def]
  exact D.localization_algebraMap (nonZeroDivisors (Poly K n)) (FractionRing (Poly K n)) p

/-- `wittLocMap` is injective because `Poly K n → FractionRing (Poly K n)` is injective. -/
lemma wittLocMap_injective (K : Type*) (n : ℕ) [Field K] :
    Function.Injective (wittLocMap K n) := by
  intro D₁ D₂ h; apply Derivation.ext; intro p
  apply IsFractionRing.injective (Poly K n) (FractionRing (Poly K n))
  rw [← wittLocMap_algebraMap D₁ p, ← wittLocMap_algebraMap D₂ p, h]

/-- If every derivation in a solvable $K$-Lie subalgebra $L \le W_n(K)$ ($\mathrm{char}(K) = 0$)
annihilates $x_0, \dots, x_{s-1}$ for some $s \le n$, then
$\mathrm{dl}(L) \le 2 (n - s)$. -/
theorem derivedLength_le_two_mul_sub_of_vanish {K : Type*} [Field K] [CharZero K] {n s : ℕ}
    (hs : s ≤ n) (L : LieSubalgebra K (Witt K n)) [LieAlgebra.IsSolvable L]
    (hvan : ∀ D ∈ L, ∀ i : Fin n, i.1 < s → (D : Witt K n) (X i) = 0) :
    LieAlgebra.derivedLength K L ≤ 2 * (n - s) := by
  classical
  let R := FractionRing (Poly K n)
  let L' : LieSubalgebra K (Derivation K R R) := L.map (wittLocMap K n)
  let f : L →ₗ⁅K⁆ L' :=
    { toFun := fun D => ⟨wittLocMap K n D.1, D.1, D.2, rfl⟩,
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _),
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _),
      map_lie' := fun {_ _} => Subtype.ext (LieHom.map_lie _ _ _) }
  have : LieAlgebra.IsSolvable L' :=
    Function.Surjective.lieAlgebra_isSolvable (f := f) fun ⟨_, D, hD, hDE⟩ =>
      ⟨⟨D, hD⟩, Subtype.ext hDE⟩
  have hdl_le : LieAlgebra.derivedLength K L ≤ LieAlgebra.derivedLength K L' :=
    derivedLength_le_of_lieHom_injective f fun _ _ h =>
      Subtype.ext (wittLocMap_injective K n (congrArg Subtype.val h))
  let idx : Finset (Fin n) := Finset.univ.filter fun i : Fin n => s ≤ i.1
  let imFin : Finset (Derivation K R R) :=
    idx.image fun i : Fin n => wittLocMap K n (MvPolynomial.pderiv i : Witt K n)
  have hspan_le : fSpan L' ≤ Submodule.span R (imFin : Set (Derivation K R R)) := by
    rw [fSpan_def, Submodule.span_le]; rintro _ ⟨D, hD, rfl⟩
    change wittLocMap K n D ∈ Submodule.span R (imFin : Set (Derivation K R R))
    have hE_sum : wittLocMap K n D = ∑ i : Fin n, algebraMap (Poly K n) R (D (X i)) •
        wittLocMap K n (MvPolynomial.pderiv i : Witt K n) := by
      conv_lhs => rw [← sum_smul_pderiv D]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [wittLocMap_def, Derivation.localization_smul, wittLocMap_def]
    rw [hE_sum]; refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i.1 < s
    · rw [hvan D hD i hi, map_zero, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, Nat.le_of_not_lt hi⟩))))
  have : Module.Finite R (Submodule.span R (imFin : Set (Derivation K R R))) :=
    Module.Finite.span_of_finite R (Finset.finite_toSet imFin)
  have : Module.Finite R (fSpan L') :=
    Module.Finite.of_injective (Submodule.inclusion hspan_le) (Submodule.inclusion_injective _)
  have hidx_card : idx.card ≤ n - s := by
    have hsub : Finset.image Fin.val idx ⊆ Finset.Ico s (s + (n - s)) :=
      Finset.image_subset_iff.mpr fun i hi =>
        Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, by have := i.2; omega⟩
    rw [← Finset.card_image_of_injOn (fun _ _ _ _ h => Fin.ext h)]
    exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Ico])
  have hrank_le : derRank L' ≤ n - s := by
    rw [derRank_def]
    have h1 := Submodule.finrank_mono hspan_le
    have h2 : Module.finrank R (Submodule.span R (imFin : Set (Derivation K R R))) ≤
        imFin.card := (finrank_span_le_card _).trans (by simp)
    have h3 : imFin.card ≤ idx.card := Finset.card_image_le
    omega
  exact hdl_le.trans ((derivedLength_le_two_mul_derRank L').trans (by omega))

/-- **Makedonskyi–Petravchuk bound for the Witt algebra**: every solvable $K$-Lie subalgebra
$L \le W_n(K)$ over a field $K$ of characteristic $0$ satisfies $\mathrm{dl}(L) \le 2 n$. -/
theorem derivedLength_le_two_mul_of_isSolvable_witt {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (L : LieSubalgebra K (Witt K n)) [LieAlgebra.IsSolvable L] :
    LieAlgebra.derivedLength K L ≤ 2 * n := by
  simpa using derivedLength_le_two_mul_sub_of_vanish (Nat.zero_le n) L
    fun _ _ i hi => (Nat.not_lt_zero i.1 hi).elim

end WittSpecialization

end MakedonskyiPetravchuk

end Papers.arxiv_2602_19601
