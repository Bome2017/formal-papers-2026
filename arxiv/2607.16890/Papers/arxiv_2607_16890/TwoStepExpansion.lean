module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2607_16890.SubspaceExpansion
import Mathlib.FieldTheory.Galois.Sylow
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Average Two-Step Expansion Dimension and Dependence on Subspace Structure

Formalizes Appendix A.3, Problem 1 of Ermes Franch, Chunlei Li, and
Angelica Piccirillo, *"Decoding Desarguesian spread codes beyond half minimum distance"*
(`arXiv:2607.16890v1`), showing that the average two-step expansion dimension
$S(X) = \frac{1}{|E^\times|} \sum_{a \in E^\times} \dim_F(X + a X)$ depends on the multiplicative
structure of $X$ (specifically $|\mathcal{X}^{-1}\mathcal{X}|$) rather than solely on $\dim_F X$,
together with explicit closed-form formulas for intermediate fields $L$ and non-subfield spans
$\mathrm{span}_F\{1, \alpha\}$, and an explicit counterexample over $\mathbb{F}_2 \subset
\mathbb{F}_{16}$.

## Main declarations

* `avgTwoStepExpansionDim`, `avgTwoStepExpansionDim_def`, `avgTwoStepExpansionDim_eq_sum`,
  `sup_scaledSubspace_algebraMap_eq_self`, `avgTwoStepExpansionDim_top`,
  `avgTwoStepExpansionDim_toSubmodule`, `ncard_invMulSet_span_one_pair`,
  `avgTwoStepExpansionDim_span_one_pair`, `avgTwoStepExpansionDim_span_lt_toSubmodule`,
  `exists_subspaces_finrank_two_avgTwoStepExpansionDim_ne`,
  `exists_galoisField_two_four_avgTwoStepExpansionDim_ne`.

## Source correspondence

* `Appendix.tex`: Subsection A.3,
  Problem 1 (lines 216–232), Lemma 6 discussion (lines 268–295).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

section ProblemOne
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma ncard_submodule_coe [Finite F] [FiniteDimensional F E] (W : Submodule F E) :
    (W : Set E).ncard = Nat.card F ^ Module.finrank F W := by
  have : Finite E := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype E; classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank (K := F) (V := W)

private lemma one_le_finrank_of_ne_bot [FiniteDimensional F E] {W : Submodule F E} (hW : W ≠ ⊥) :
    1 ≤ Module.finrank F W := Nat.succ_le_of_lt (by
  rw [← finrank_bot F E]; exact Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hW))

variable (F) in
/-- Average two-step expansion dimension $S(X) = \frac{1}{|E^\times|} \sum_{a \in E^\times}
\dim_F(X + a X)$ over all nonzero multipliers $a \in E^\times$. -/
noncomputable def avgTwoStepExpansionDim (X : Submodule F E) : ℚ :=
  (∑ᶠ a : {x : E // x ≠ 0}, (Module.finrank F ↥(X ⊔ scaledSubspace F (a : E) X) : ℚ)) /
    (Nat.card {x : E // x ≠ 0} : ℚ)

variable (F) in
/-- Definitional characterization of `avgTwoStepExpansionDim`. -/
lemma avgTwoStepExpansionDim_def (X : Submodule F E) :
    avgTwoStepExpansionDim F X =
      (∑ᶠ a : {x : E // x ≠ 0}, (Module.finrank F ↥(X ⊔ scaledSubspace F (a : E) X) : ℚ)) /
        (Nat.card {x : E // x ≠ 0} : ℚ) := by rfl

/-- Sum evaluation of `avgTwoStepExpansionDim` over a `Fintype` of nonzero elements. -/
lemma avgTwoStepExpansionDim_eq_sum [Fintype {x : E // x ≠ 0}] (X : Submodule F E) :
    avgTwoStepExpansionDim F X =
      (∑ a : {x : E // x ≠ 0}, (Module.finrank F ↥(X ⊔ scaledSubspace F (a : E) X) : ℚ)) /
        (Nat.card {x : E // x ≠ 0} : ℚ) := by
  rw [avgTwoStepExpansionDim_def, finsum_eq_sum_of_fintype]

private lemma natCard_ne_zero_eq [Finite F] [FiniteDimensional F E] :
    Nat.card {x : E // x ≠ 0} = Nat.card F ^ Module.finrank F E - 1 := by
  have : Finite E := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype E; classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.erase (0 : E)) (by simp),
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    Module.card_eq_pow_finrank (K := F) (V := E)]

private lemma avgTwoStepExpansionDim_eq_const_sub [Finite F] [FiniteDimensional F E]
    [Fintype {x : E // x ≠ 0}] (X : Submodule F E) (c : ℚ) (g : {x : E // x ≠ 0} → ℚ)
    (hg : ∀ a : {x : E // x ≠ 0}, (Module.finrank F ↥(X ⊔ scaledSubspace F (a : E) X) : ℚ) =
      c - g a) :
    avgTwoStepExpansionDim F X =
      c - (∑ a, g a) / ((Nat.card F ^ Module.finrank F E - 1 : ℕ) : ℚ) := by
  have hden : (0 : ℚ) < ((Nat.card F ^ Module.finrank F E - 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (one_lt_pow₀ Finite.one_lt_card Module.finrank_pos.ne')
  rw [avgTwoStepExpansionDim_eq_sum, natCard_ne_zero_eq (F := F) (E := E)]
  simp_rw [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, natCard_ne_zero_eq (F := F) (E := E), nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hden.ne']

private lemma sum_ite_mem_ne_zero [Finite E] [Fintype {x : E // x ≠ 0}] (S : Set E)
    (h0 : (0 : E) ∈ S) [DecidablePred (· ∈ S)] :
    (∑ a : {x : E // x ≠ 0}, if (a : E) ∈ S then (1 : ℚ) else 0) = ((S.ncard - 1 : ℕ) : ℚ) := by
  classical
  let hs := Set.toFinite S
  have hbij : (Finset.univ.filter (fun a : {x : E // x ≠ 0} ↦ (a : E) ∈ S)).card =
      (hs.toFinset.erase 0).card :=
    Finset.card_bij (fun a _ ↦ (a : E))
      (fun a ha ↦ Finset.mem_erase.mpr ⟨a.2, hs.mem_toFinset.mpr (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hs.mem_toFinset.mp (Finset.mem_erase.mp hx).2⟩, rfl⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj, hbij,
    Finset.card_erase_of_mem (hs.mem_toFinset.mpr h0), ← Set.ncard_eq_toFinset_card S hs]

/-- Scaling an $F$-subspace $X \le E$ by any element $c \in F$ does not enlarge $X$. -/
lemma sup_scaledSubspace_algebraMap_eq_self (X : Submodule F E) (c : F) :
    X ⊔ scaledSubspace F (algebraMap F E c) X = X := by
  rw [sup_eq_left]; intro z hz; rcases mem_scaledSubspace_iff.mp hz with ⟨x, hx, rfl⟩
  rw [← Algebra.smul_def]; exact X.smul_mem c hx

@[simp, grind =] lemma avgTwoStepExpansionDim_top [Finite F] [FiniteDimensional F E] :
    avgTwoStepExpansionDim F (⊤ : Submodule F E) = (Module.finrank F E : ℚ) := by
  have : Finite E := Module.finite_of_finite F
  have : Fintype {x : E // x ≠ 0} := Fintype.ofFinite _
  rw [avgTwoStepExpansionDim_eq_const_sub ⊤ (Module.finrank F E : ℚ) (fun _ ↦ 0)
    (fun _ ↦ by rw [top_sup_eq, finrank_top, sub_zero]), Finset.sum_const_zero, zero_div, sub_zero]

/-- Closed-form average two-step expansion dimension for an intermediate field $L$ of $E / F$:
$S(L) = 2 \dim_F L - \frac{(q^{\dim_F L} - 1) \dim_F L}{q^{\dim_F E} - 1}$. -/
theorem avgTwoStepExpansionDim_toSubmodule [Finite F] [FiniteDimensional F E]
    (L : IntermediateField F E) :
    avgTwoStepExpansionDim F L.toSubmodule =
      2 * (Module.finrank F L : ℚ) -
        ((Nat.card F ^ Module.finrank F L - 1 : ℕ) : ℚ) * (Module.finrank F L : ℚ) /
          ((Nat.card F ^ Module.finrank F E - 1 : ℕ) : ℚ) := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype E; classical
  set d := Module.finrank F L; have hd_sub : Module.finrank F L.toSubmodule = d := rfl
  rw [avgTwoStepExpansionDim_eq_const_sub L.toSubmodule (2 * (d : ℚ))
    (fun a ↦ (d : ℚ) * if (a : E) ∈ (L.toSubmodule : Set E) then 1 else 0) (fun a ↦ by
      split_ifs with ha
      · rw [sup_scaledSubspace_toSubmodule_eq_self ha]; change (d : ℚ) = 2 * d - d * 1; ring
      · rw [finrank_sup_scaledSubspace_toSubmodule_of_notMem ha]; push_cast; ring),
    ← Finset.mul_sum, sum_ite_mem_ne_zero (L.toSubmodule : Set E) L.zero_mem,
    ncard_submodule_coe, hd_sub, mul_comm (d : ℚ), mul_div_assoc]

private lemma finrank_span_one_pair_of_linIndep {α : E}
    (hlin : LinearIndependent F ![1, α, α ^ 2]) :
    Module.finrank F (Submodule.span F ({1, α} : Set E)) = 2 := by
  have hpair : LinearIndependent F ![1, α] := by
    convert hlin.comp ![0, 1] (by decide) using 1; ext i; fin_cases i <;> rfl
  have hrange : Set.range ![1, α] = ({1, α} : Set E) := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [← hrange, finrank_span_eq_card hpair, Fintype.card_fin]

private lemma mem_range_algebraMap_of_sup_span_one_pair_eq {α a : E}
    (hlin : LinearIndependent F ![1, α, α ^ 2])
    (hsup : Submodule.span F ({1, α} : Set E) ⊔
      scaledSubspace F a (Submodule.span F ({1, α} : Set E)) =
        Submodule.span F ({1, α} : Set E)) : a ∈ Set.range (algebraMap F E) := by
  have hle := sup_eq_left.mp hsup
  have haX : a ∈ Submodule.span F ({1, α} : Set E) := by
    simpa using hle (mem_scaledSubspace_iff.mpr ⟨1, Submodule.subset_span (by simp), rfl⟩)
  have haαX : a * α ∈ Submodule.span F ({1, α} : Set E) :=
    hle (mem_scaledSubspace_iff.mpr ⟨α, Submodule.subset_span (by simp), rfl⟩)
  rcases Submodule.mem_span_pair.mp haX with ⟨c₀, c₁, rfl⟩
  rcases Submodule.mem_span_pair.mp haαX with ⟨d₀, d₁, hrel⟩; rw [linearIndependent_iff'] at hlin
  have hsum : ∑ i : Fin 3, ![d₀, d₁ - c₀, -c₁] i • ![1, α, α ^ 2] i = 0 := by
    simp [Fin.sum_univ_three, Algebra.smul_def] at hrel ⊢; linear_combination hrel
  have hc₁ : c₁ = 0 := neg_eq_zero.mp (hlin Finset.univ _ hsum 2 (Finset.mem_univ 2))
  exact ⟨c₀, by simp [hc₁, Algebra.smul_def]⟩

private lemma finrank_sup_span_one_pair_gt_two [FiniteDimensional F E] {α a : E}
    (hlin : LinearIndependent F ![1, α, α ^ 2]) (haF : a ∉ Set.range (algebraMap F E)) :
    3 ≤ Module.finrank F ↥(Submodule.span F ({1, α} : Set E) ⊔
      scaledSubspace F a (Submodule.span F ({1, α} : Set E))) := by
  set X := Submodule.span F ({1, α} : Set E)
  have hdimX : Module.finrank F X = 2 := finrank_span_one_pair_of_linIndep hlin
  have hge2 : 2 ≤ Module.finrank F ↥(X ⊔ scaledSubspace F a X) :=
    hdimX ▸ Submodule.finrank_mono (le_sup_left : X ≤ X ⊔ scaledSubspace F a X)
  have hne2 : Module.finrank F ↥(X ⊔ scaledSubspace F a X) ≠ 2 := fun h2 ↦
    haF (mem_range_algebraMap_of_sup_span_one_pair_eq hlin
      (Submodule.eq_of_le_of_finrank_eq le_sup_left (hdimX.trans h2.symm)).symm)
  omega

/-- When $1, \alpha, \alpha^2$ are $F$-linearly independent, $|\mathcal{X}^{-1}\mathcal{X}| = q^3$
for $X = \mathrm{span}_F\{1, \alpha\}$. -/
theorem ncard_invMulSet_span_one_pair [Finite F] [FiniteDimensional F E] {α : E}
    (hlin : LinearIndependent F ![1, α, α ^ 2]) :
    (invMulSet (Submodule.span F ({1, α} : Set E))).ncard = Nat.card F ^ 3 := by
  have : Finite E := Module.finite_of_finite F; let X := Submodule.span F ({1, α} : Set E)
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hdimX : Module.finrank F X = 2 := finrank_span_one_pair_of_linIndep hlin
  have hX_ne : X ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdimX; omega
  have heq := (invMulSet_sdiff_mul_sub_one_bounds (F := F) X).2 <|
    fun z hz x₁ hx₁ x₂ hx₂ _ _ hz₁ hz₂ hpair ↦ by
      have hz0 : z ≠ 0 := fun h ↦ hz.2 ⟨0, by simp [h]⟩
      have hle2 := le_finrank_inf_scaledSubspace_of_mem_iInf (fun i ↦ by fin_cases i <;> assumption)
        hpair hz0 ((Submodule.mem_iInf _).mpr fun i : Fin 2 ↦ by fin_cases i <;> assumption)
      have hge3 := finrank_sup_span_one_pair_gt_two hlin hz.2
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq X (scaledSubspace F z X)
      dsimp only [X] at hle2 hgrass
      rw [finrank_scaledSubspace hz0 X, hdimX] at hgrass; omega
  rw [hdimX] at heq
  have htot : (invMulSet X).ncard * (Nat.card F - 1) = Nat.card F ^ 3 * (Nat.card F - 1) := by
    rw [← Set.ncard_sdiff_add_ncard_of_subset (range_algebraMap_subset_invMulSet hX_ne)
      (Set.toFinite _), Set.ncard_range_of_injective (algebraMap F E).injective, add_mul, heq]
    have hq2 : Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
    zify [hq2, (by omega : 1 ≤ Nat.card F), (by omega : 1 ≤ Nat.card F ^ 2)]; ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < Nat.card F - 1) htot

/-- Closed-form average two-step expansion dimension for $X = \mathrm{span}_F\{1, \alpha\}$ when
$1, \alpha, \alpha^2$ are $F$-linearly independent:
$S(X) = 4 - \frac{q^3 + q - 2}{q^{\dim_F E} - 1}$. -/
theorem avgTwoStepExpansionDim_span_one_pair [Finite F] [FiniteDimensional F E] {α : E}
    (hlin : LinearIndependent F ![1, α, α ^ 2]) :
    avgTwoStepExpansionDim F (Submodule.span F ({1, α} : Set E)) =
      4 - ((Nat.card F ^ 3 + Nat.card F - 2 : ℕ) : ℚ) /
        ((Nat.card F ^ Module.finrank F E - 1 : ℕ) : ℚ) := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype E; classical
  set X := Submodule.span F ({1, α} : Set E); set F₀ : Set E := Set.range (algebraMap F E)
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hdimX : Module.finrank F X = 2 := finrank_span_one_pair_of_linIndep hlin
  have hF₀_sub : F₀ ⊆ invMulSet X :=
    range_algebraMap_subset_invMulSet (fun h ↦ by rw [h, finrank_bot] at hdimX; omega)
  rw [avgTwoStepExpansionDim_eq_const_sub X 4
    (fun a ↦ (if (a : E) ∈ invMulSet X then (1 : ℚ) else 0) +
      (if (a : E) ∈ F₀ then (1 : ℚ) else 0)) (fun a ↦ by
      split_ifs with haI haF haF
      · rcases haF with ⟨c, hc⟩
        rw [← hc, sup_scaledSubspace_algebraMap_eq_self, hdimX]; norm_num
      · have hinf := one_le_finrank_of_ne_bot
          (mt disjoint_iff.mpr ((not_disjoint_scaledSubspace_iff_mem_invMulSet a.2).mpr haI))
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq X (scaledSubspace F (a : E) X)
        have hge3 := finrank_sup_span_one_pair_gt_two hlin haF
        dsimp only [X] at hinf hgrass
        rw [finrank_scaledSubspace a.2 X, hdimX] at hgrass
        rw [show Module.finrank F ↥(X ⊔ scaledSubspace F (a : E) X) = 3 by
          dsimp only [X]; omega]; norm_num
      · exact (haI (hF₀_sub haF)).elim
      · rw [(finrank_sup_scaledSubspace_eq_two_mul_iff_notMem_invMulSet a.2).mpr haI, hdimX]
        norm_num),
    Finset.sum_add_distrib, sum_ite_mem_ne_zero (invMulSet X) (hF₀_sub ⟨0, map_zero _⟩),
    sum_ite_mem_ne_zero F₀ ⟨0, map_zero _⟩, ncard_invMulSet_span_one_pair hlin,
    Set.ncard_range_of_injective (algebraMap F E).injective]
  have hq3 : 1 ≤ Nat.card F ^ 3 := Nat.one_le_pow 3 _ (by omega)
  congr 2; exact_mod_cast (by omega : (Nat.card F ^ 3 - 1) + (Nat.card F - 1) =
    Nat.card F ^ 3 + Nat.card F - 2)

/-- When $\dim_F L = 2$ and $1, \alpha, \alpha^2$ are $F$-linearly independent,
$S(\mathrm{span}_F\{1, \alpha\}) < S(L)$. -/
theorem avgTwoStepExpansionDim_span_lt_toSubmodule [Finite F] [FiniteDimensional F E]
    {L : IntermediateField F E} (hL : Module.finrank F L = 2) {α : E}
    (hlin : LinearIndependent F ![1, α, α ^ 2]) :
    avgTwoStepExpansionDim F (Submodule.span F ({1, α} : Set E)) <
      avgTwoStepExpansionDim F L.toSubmodule := by
  rw [avgTwoStepExpansionDim_span_one_pair hlin, avgTwoStepExpansionDim_toSubmodule, hL]
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hk : 3 ≤ Module.finrank F E := by simpa using hlin.fintype_card_le_finrank
  have hden : (0 : ℚ) < ((Nat.card F ^ Module.finrank F E - 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega))
  rw [show (2 : ℚ) * (2 : ℕ) = 4 by norm_num, sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right hden]
  have hq2 : 4 ≤ Nat.card F ^ 2 := Nat.pow_le_pow_left hq 2
  have hq3 : 8 ≤ Nat.card F ^ 3 := Nat.pow_le_pow_left hq 3
  have hstrict : (Nat.card F ^ 2 - 1) * 2 < Nat.card F ^ 3 + Nat.card F - 2 := by
    zify [(by omega : 1 ≤ Nat.card F ^ 2), (by omega : 2 ≤ Nat.card F ^ 3 + Nat.card F)]
    have hq' : (2 : ℤ) ≤ Nat.card F := by exact_mod_cast hq
    nlinarith [sq_nonneg ((Nat.card F : ℤ) - 1)]
  exact_mod_cast hstrict

private lemma exists_subfield_and_linIndep_of_finrank_four [Finite F] [FiniteDimensional F E]
    (hE : Module.finrank F E = 4) :
    ∃ (L : IntermediateField F E) (α : E),
      Module.finrank F L = 2 ∧ LinearIndependent F ![1, α, α ^ 2] := by
  have : Finite E := Module.finite_of_finite F
  obtain ⟨L, hLE⟩ := IsGalois.exists_intermediateField_finrank_pow_prime Nat.prime_two
    (show 2 ^ 1 ∣ Module.finrank F E by rw [hE]; decide)
  have hL : Module.finrank F L = 2 := by
    have hmul := Module.finrank_mul_finrank F L E; rw [hLE, pow_one, hE] at hmul; omega
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) α)
  have hdim_pb : pb.dim = 4 := by
    rw [← pb.finrank, hα]
    exact (IntermediateField.topEquiv (F := F) (E := E)).toLinearEquiv.finrank_eq.trans hE
  have hcomp := (pb.basis.linearIndependent.map'
    (IntermediateField.adjoin F {α}).toSubmodule.subtype (Submodule.ker_subtype _)).comp
    (Fin.castLE (by omega : 3 ≤ pb.dim)) (Fin.castLE_injective _)
  have hfun : (fun i : Fin pb.dim ↦ (pb.basis i : E)) ∘ Fin.castLE (by omega : 3 ≤ pb.dim) =
      ![1, α, α ^ 2] := by
    ext i; rw [Function.comp_apply, PowerBasis.coe_basis]
    have hgen : (pb.gen : E) = α := by simp [pb, IntermediateField.adjoin.powerBasis_gen]
    fin_cases i <;> simp [hgen, sq]
  exact ⟨L, α, hL, hfun ▸ hcomp⟩

/-- In every degree-$4$ extension $E / F$ over a finite field $F$, there exist two $2$-dimensional
$F$-subspaces $X_1, X_2 \le E$ with $S(X_2) < S(X_1)$. -/
theorem exists_subspaces_finrank_two_avgTwoStepExpansionDim_ne [Finite F] [FiniteDimensional F E]
    (hE : Module.finrank F E = 4) :
    ∃ X₁ X₂ : Submodule F E,
      Module.finrank F X₁ = 2 ∧ Module.finrank F X₂ = 2 ∧
        avgTwoStepExpansionDim F X₂ < avgTwoStepExpansionDim F X₁ := by
  obtain ⟨L, α, hL, hlin⟩ := exists_subfield_and_linIndep_of_finrank_four hE
  exact ⟨L.toSubmodule, Submodule.span F ({1, α} : Set E), hL,
    finrank_span_one_pair_of_linIndep hlin, avgTwoStepExpansionDim_span_lt_toSubmodule hL hlin⟩

/-- Concrete instantiation over $F = \mathbb{F}_2$ and $E = \mathbb{F}_{16}$ (`GaloisField 2 4`):
two $2$-dimensional $\mathbb{F}_2$-subspaces attain $S(X_1) = 18/5$ and $S(X_2) = 52/15 \neq 18/5$.
-/
theorem exists_galoisField_two_four_avgTwoStepExpansionDim_ne :
    ∃ X₁ X₂ : Submodule (ZMod 2) (GaloisField 2 4),
      Module.finrank (ZMod 2) X₁ = 2 ∧ Module.finrank (ZMod 2) X₂ = 2 ∧
        avgTwoStepExpansionDim (ZMod 2) X₁ = 18 / 5 ∧
        avgTwoStepExpansionDim (ZMod 2) X₂ = 52 / 15 ∧
        avgTwoStepExpansionDim (ZMod 2) X₁ ≠ avgTwoStepExpansionDim (ZMod 2) X₂ := by
  have hE : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by decide)
  obtain ⟨L, α, hL, hlin⟩ := exists_subfield_and_linIndep_of_finrank_four hE
  refine ⟨L.toSubmodule, Submodule.span (ZMod 2) ({1, α} : Set (GaloisField 2 4)), hL,
    finrank_span_one_pair_of_linIndep hlin, ?_, ?_,
    (avgTwoStepExpansionDim_span_lt_toSubmodule hL hlin).ne'⟩
  · rw [avgTwoStepExpansionDim_toSubmodule, hL, hE, Nat.card_zmod]; norm_num
  · rw [avgTwoStepExpansionDim_span_one_pair hlin, hE, Nat.card_zmod]; norm_num

end ProblemOne

end Papers.arxiv_2607_16890
