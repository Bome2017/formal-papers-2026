module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congyi Luo, "A proof of the
   Athanasiadis-Chapoton ordinal-sum conjecture", arXiv:2609.28507v1,
   https://arxiv.org/abs/2609.28507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28507.OrdinalSumOrder
public import Papers.arxiv_2609_28507.OrdinalSumShear

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Positivity

/-!
# The Ordinal-Sum Product Formula and Its Consequences

This module formalizes the main $h^*$-polynomial and normalized-volume product theorems and their
consequences in Congyi Luo, *"A proof of the Athanasiadis–Chapoton ordinal-sum conjecture"*
(`arXiv:2609.28507v1`), under standard Lean axioms:
1. Shell enumeration (`shellCount`, `shellSeries`) by integer dilation scale and
   $A_E(X) = (1 - X)\,\mathrm{Ehr}_E(X)$.
2. Shell convolution under `ordinalShearIntEquiv`, $\mathrm{Ehr}_{A \oplus B}(X) =
   (1 - X)\,\mathrm{Ehr}_A(X)\,\mathrm{Ehr}_B(X)$, and the product formulas
   $h^*(\mathcal{R}_{A \oplus B}^\vee; X) = h^*(\mathcal{R}_A^\vee; X)\,
   h^*(\mathcal{R}_B^\vee; X)$ and $\mathrm{Vol}_{\mathbb{Z}}(\mathcal{R}_{A \oplus B}^\vee) =
   \mathrm{Vol}_{\mathbb{Z}}(\mathcal{R}_A^\vee)\,\mathrm{Vol}_{\mathbb{Z}}(\mathcal{R}_B^\vee)$.
3. Iterated ordinal-sum (`Σₗ`) product formulas over finite linear orders and `Fin k`.
4. Explicit product formulas for preorders with totally ordered equivalence classes, finite linear
   orders, and a concrete non-antisymmetric 5-element witness ($d_1 = 2, d_2 = 3$).
5. Reduction of the opposite-preorder conjecture to ordinal-sum indecomposable preorders, its
   unconditional proof for finite total preorders, and the combinatorial statistic problem.

## Main declarations

- `Papers.arxiv_2609_28507.shellCount`, `Papers.arxiv_2609_28507.shellSeries`,
  `Papers.arxiv_2609_28507.shellCount_eq_ncard_preorderIntScale`,
  `Papers.arxiv_2609_28507.shellSeries_eq_one_sub_X_mul_ehrhartSeries`: integer-scale shell counts
  and series.
- `Papers.arxiv_2609_28507.ehrCount_polarPreorderPolytope_ordinalSum_eq_sum_shellCount`,
  `Papers.arxiv_2609_28507.ehrhartSeries_polarPreorderPolytope_ordinalSum`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_ordinalSum`,
  `Papers.arxiv_2609_28507.normalizedVolume_polarPreorderPolytope_ordinalSum`: main binary product
  theorems.
- `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_sigmaLex`,
  `Papers.arxiv_2609_28507.normalizedVolume_polarPreorderPolytope_sigmaLex`: iterated ordinal-sum
  factorizations.
- `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_indiscreteBlocks`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_of_total`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_of_linearOrder`,
  `Papers.arxiv_2609_28507.two_three_indiscrete_ordinalSum_witness`: total-quotient products and
  concrete witness.
- `Papers.arxiv_2609_28507.PolarPreorderOppositeConjectureFor.ordinalSum`,
  `Papers.arxiv_2609_28507.IsOrdinalSumIndecomposable`,
  `Papers.arxiv_2609_28507.athanasiadisChapotonOppositeConjecture_iff_forall_indecomposable`,
  `Papers.arxiv_2609_28507.polarPreorderOppositeConjectureFor_of_total`,
  `Papers.arxiv_2609_28507.ExistsCombinatorialHStarInterpretation`: opposite-conjecture reductions
  and open problem.

## Source correspondence

- `sections/introduction.tex` (`arXiv:2609.28507v1`,
  `\label{main}`, `\label{hproduct}`):
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_ordinalSum`
- `sections/ehrhart.tex` (`arXiv:2609.28507v1`, `\label{shell}`,
  `\label{shellseries}`, `\label{countconvolution}`):
  `Papers.arxiv_2609_28507.ehrCount_polarPreorderPolytope_mono`,
  `Papers.arxiv_2609_28507.shellCount`,
  `Papers.arxiv_2609_28507.shellCount_eq_ncard_preorderIntScale`,
  `Papers.arxiv_2609_28507.shellCount_eq_ncard_preorderGauge`,
  `Papers.arxiv_2609_28507.shellSeries`,
  `Papers.arxiv_2609_28507.shellSeries_eq_one_sub_X_mul_ehrhartSeries`,
  `Papers.arxiv_2609_28507.ehrCount_polarPreorderPolytope_ordinalSum_eq_sum_shellCount`,
  `Papers.arxiv_2609_28507.ehrhartSeries_polarPreorderPolytope_ordinalSum`
- `sections/consequences.tex` (`arXiv:2609.28507v1`,
  `\label{multiple}`): `Papers.arxiv_2609_28507.normalizedVolume_polarPreorderPolytope_ordinalSum`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_finSigmaLex`,
  `Papers.arxiv_2609_28507.normalizedVolume_polarPreorderPolytope_finSigmaLex`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_sigmaLex`,
  `Papers.arxiv_2609_28507.normalizedVolume_polarPreorderPolytope_sigmaLex`
- `sections/equivalence.tex` (`arXiv:2609.28507v1`,
  `\label{app:equivalence}`): `hStarPoly_polarPreorderPolytope_indiscreteBlocks`,
  `Papers.arxiv_2609_28507.normalizedVolume_polarPreorderPolytope_indiscreteBlocks`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_indiscreteBlocks_perm`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_of_total`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_of_total_prod`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_of_linearOrder`,
  `Papers.arxiv_2609_28507.normalizedVolume_polarPreorderPolytope_of_linearOrder`,
  `Papers.arxiv_2609_28507.two_three_indiscrete_ordinalSum_witness`
- `sections/discussion.tex` (`arXiv:2609.28507v1`,
  `\label{dualconjecture}`, `\label{combinatorial}`):
  `Papers.arxiv_2609_28507.PolarPreorderOppositeConjectureFor.ordinalSum`,
  `Papers.arxiv_2609_28507.PolarPreorderOppositeConjectureFor.sigmaLex`,
  `Papers.arxiv_2609_28507.IsOrdinalSumIndecomposable`,
  `Papers.arxiv_2609_28507.athanasiadisChapotonOppositeConjecture_iff_forall_indecomposable`,
  `Papers.arxiv_2609_28507.polarPreorderOppositeConjectureFor_of_total`,
  `Papers.arxiv_2609_28507.hStarPoly_indiscreteBlocks_eq_sum_totalQuotientStat`,
  `Papers.arxiv_2609_28507.ExistsCombinatorialHStarInterpretation`
-/

@[expose] public section

open scoped Pointwise Polynomial

namespace Papers.arxiv_2609_28507

open Order LatticePolytope

/-! ### Shell enumeration by integer dilation scale -/

section ShellEnumeration

private lemma latticeSet_polarPreorderPolytope_mono (E : Type*) [Preorder E] [Finite E]
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    LatticePolytope.latticeSet (polarPreorderPolytope E) r₁ ⊆
      LatticePolytope.latticeSet (polarPreorderPolytope E) r₂ := by
  intro z hz
  by_cases hr₂ : r₂ = 0
  · obtain rfl : r₁ = 0 := by omega
    subst hr₂; exact hz
  · have hr₂_pos : (0 : ℝ) < (r₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr₂)
    rcases LatticePolytope.mem_latticeSet.mp hz with ⟨x, hx, hrx⟩
    let t : ℝ := (r₁ : ℝ) / (r₂ : ℝ)
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg r₁) hr₂_pos.le
    have ht1 : t ≤ 1 := (div_le_one hr₂_pos).mpr (Nat.cast_le.mpr hr)
    have htx : t • x ∈ polarPreorderPolytope E := by
      simpa only [smul_zero, add_zero] using (convex_polarPreorderPolytope E) hx
        (zero_mem_polarPreorderPolytope E) ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    refine LatticePolytope.mem_latticeSet.mpr ⟨t • x, htx, ?_⟩
    change (r₂ : ℝ) • (t • x) = _
    rw [smul_smul, mul_div_cancel₀ _ hr₂_pos.ne']
    exact hrx

/-- Monotonicity of integer-dilation lattice counts on `Order.polarPreorderPolytope E` for any
finite preorder `E`, since $0 \in \mathcal{R}_\tau^\vee$ makes the dilates nested. -/
theorem ehrCount_polarPreorderPolytope_mono (E : Type*) [Preorder E] [Finite E]
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    LatticePolytope.ehrCount (polarPreorderPolytope E) r₁ ≤
      LatticePolytope.ehrCount (polarPreorderPolytope E) r₂ := by
  rw [LatticePolytope.ehrCount_def, LatticePolytope.ehrCount_def]
  exact Set.ncard_le_ncard (latticeSet_polarPreorderPolytope_mono E hr)
    (LatticePolytope.finite_latticeSet_of_isBounded (isBounded_polarPreorderPolytope E) r₂)

/-- The $r$-th dilation shell count $a_E(r) = L_E(r) - L_E(r - 1)$ (with $L_E(-1) = 0$) of
`Order.polarPreorderPolytope E`. -/
noncomputable def shellCount (E : Type*) [Preorder E] (r : ℕ) : ℕ :=
  match r with
  | 0 => LatticePolytope.ehrCount (polarPreorderPolytope E) 0
  | r + 1 =>
    LatticePolytope.ehrCount (polarPreorderPolytope E) (r + 1) -
      LatticePolytope.ehrCount (polarPreorderPolytope E) r

/-- Definitional characterization of `Order.shellCount`. -/
theorem shellCount_def (E : Type*) [Preorder E] (r : ℕ) :
    shellCount E r =
      match r with
      | 0 => LatticePolytope.ehrCount (polarPreorderPolytope E) 0
      | r + 1 =>
        LatticePolytope.ehrCount (polarPreorderPolytope E) (r + 1) -
          LatticePolytope.ehrCount (polarPreorderPolytope E) r := rfl

/-- At scale $r = 0$, `Order.shellCount E 0 = 1` for every preorder `E`. -/
@[simp] theorem shellCount_zero (E : Type*) [Preorder E] : shellCount E 0 = 1 :=
  LatticePolytope.ehrCount_zero (polarPreorderPolytope_nonempty E)

/-- For $r \ge 0$, `Order.shellCount E (r + 1) = ehrCount ... (r + 1) - ehrCount ... r`. -/
theorem shellCount_succ (E : Type*) [Preorder E] (r : ℕ) :
    shellCount E (r + 1) =
      LatticePolytope.ehrCount (polarPreorderPolytope E) (r + 1) -
        LatticePolytope.ehrCount (polarPreorderPolytope E) r := rfl

/-- Guarded additive recovery of `ehrCount` from `Order.shellCount` without truncated subtraction.
-/
theorem add_shellCount_succ (E : Type*) [Preorder E] [Finite E] (r : ℕ) :
    LatticePolytope.ehrCount (polarPreorderPolytope E) r + shellCount E (r + 1) =
      LatticePolytope.ehrCount (polarPreorderPolytope E) (r + 1) := by
  rw [shellCount_succ]
  exact Nat.add_sub_of_le (ehrCount_polarPreorderPolytope_mono E (Nat.le_succ r))

private lemma finite_setOf_preorderIntScale_eq (E : Type*) [Preorder E] [Fintype E] [Nonempty E]
    (r : ℕ) : {z : E → ℤ | preorderIntScale E z = r}.Finite :=
  (LatticePolytope.finite_latticeSet_of_isBounded (isBounded_polarPreorderPolytope E) r).subset
    fun _ hz ↦ (mem_latticeSet_polarPreorderPolytope_iff E).mpr (le_of_eq hz)

/-- For any finite nonempty preorder `E` and $r \in \mathbb{N}$, `Order.shellCount E r` counts the
integer lattice points $z \in \mathbb{Z}^E$ whose integer dilation scale `preorderIntScale E z`
equals $r$. -/
theorem shellCount_eq_ncard_preorderIntScale (E : Type*) [Preorder E] [Fintype E] [Nonempty E]
    (r : ℕ) :
    shellCount E r = Set.ncard {z : E → ℤ | preorderIntScale E z = r} := by
  cases r with
  | zero =>
    have hset : {z : E → ℤ | preorderIntScale E z = 0} =
        LatticePolytope.latticeSet (polarPreorderPolytope E) 0 := by
      ext z
      rw [Set.mem_ofPred_eq, mem_latticeSet_polarPreorderPolytope_iff E, Nat.le_zero]
    rw [shellCount_def, LatticePolytope.ehrCount_def, hset]
  | succ r =>
    have hset : {z : E → ℤ | preorderIntScale E z = r + 1} =
        LatticePolytope.latticeSet (polarPreorderPolytope E) (r + 1) \
          LatticePolytope.latticeSet (polarPreorderPolytope E) r := by
      ext z
      rw [Set.mem_ofPred_eq, Set.mem_sdiff, mem_latticeSet_polarPreorderPolytope_iff E,
        mem_latticeSet_polarPreorderPolytope_iff E]
      omega
    rw [shellCount_succ, LatticePolytope.ehrCount_def, LatticePolytope.ehrCount_def, hset,
      Set.ncard_sdiff (latticeSet_polarPreorderPolytope_mono E (Nat.le_succ r))
        (LatticePolytope.finite_latticeSet_of_isBounded (isBounded_polarPreorderPolytope E) r)]

/-- Real-gauge form of shell enumeration: `Order.shellCount E r` counts the integer points
$z \in \mathbb{Z}^E$ with $\gamma_\tau(z) = r$. -/
theorem shellCount_eq_ncard_preorderGauge (E : Type*) [Preorder E] [Finite E] [Nonempty E]
    (r : ℕ) :
    shellCount E r =
      Set.ncard {z : E → ℤ | preorderGauge E (LatticePolytope.intCast z) = (r : ℝ)} := by
  have := Fintype.ofFinite E
  rw [shellCount_eq_ncard_preorderIntScale E r]
  congr 1; ext z
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← coe_preorderIntScale E z, Nat.cast_inj]

/-- Formal generating power series $A_E(X) = \sum_{r \ge 0} a_E(r)\, X^r$ of `Order.shellCount E`.
-/
noncomputable def shellSeries (E : Type*) [Preorder E] : PowerSeries ℝ :=
  PowerSeries.mk fun r ↦ (shellCount E r : ℝ)

/-- Definitional characterization of `Order.shellSeries`. -/
theorem shellSeries_def (E : Type*) [Preorder E] :
    shellSeries E = PowerSeries.mk fun r ↦ (shellCount E r : ℝ) := rfl

@[simp, grind =] lemma coeff_shellSeries (E : Type*) [Preorder E] (r : ℕ) :
    PowerSeries.coeff r (shellSeries E) = (shellCount E r : ℝ) := by
  rw [shellSeries_def, PowerSeries.coeff_mk]

/-- Formal power series identity $A_E(X) = (1 - X)\,\mathrm{Ehr}_{\mathcal{R}_\tau^\vee}(X)$ for
every finite preorder `E`. -/
theorem shellSeries_eq_one_sub_X_mul_ehrhartSeries (E : Type*) [Preorder E] [Finite E] :
    shellSeries E =
      (1 - PowerSeries.X : PowerSeries ℝ) *
        LatticePolytope.ehrhartSeries (polarPreorderPolytope E) := by
  ext r
  rw [coeff_shellSeries]
  cases r with
  | zero =>
    rw [shellCount_zero, Nat.cast_one, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub,
      map_one, PowerSeries.constantCoeff_X, sub_zero, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, LatticePolytope.coeff_ehrhartSeries,
      LatticePolytope.ehrCount_zero (polarPreorderPolytope_nonempty E), Nat.cast_one]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
      LatticePolytope.coeff_ehrhartSeries, LatticePolytope.coeff_ehrhartSeries]
    have hadd := congrArg (Nat.cast (R := ℝ)) (add_shellCount_succ E n)
    rw [Nat.cast_add] at hadd
    linarith

end ShellEnumeration

/-! ### Shell convolution and main ordinal-sum product theorems -/

section MainProductTheorem

/-- Convolution formula for the $m$-th dilation lattice-point count of an ordinal sum of finite
nonempty preorders:
$L_{A \oplus B}(m) = \sum_{r + s \le m} a_A(r)\, a_B(s)$. -/
theorem ehrCount_polarPreorderPolytope_ordinalSum_eq_sum_shellCount
    (A B : Type*) [Preorder A] [Preorder B] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (m : ℕ) :
    LatticePolytope.ehrCount (polarPreorderPolytope (A ⊕ₗ B)) m =
      ∑ rs ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
          (fun rs ↦ rs.1 + rs.2 ≤ m),
        shellCount A rs.1 * shellCount B rs.2 := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have : Nonempty (A ⊕ₗ B) := ⟨Sum.inlₗ (Classical.arbitrary A)⟩
  let Im : Finset (ℕ × ℕ) :=
    (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun rs ↦ rs.1 + rs.2 ≤ m)
  have hmemIm : ∀ rs : ℕ × ℕ, rs ∈ Im ↔ rs.1 + rs.2 ≤ m := fun ⟨r, s⟩ ↦ by
    simp only [Im, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩
  let SA : ℕ → Set (A → ℤ) := fun r ↦ {x | preorderIntScale A x = r}
  let SB : ℕ → Set (B → ℤ) := fun s ↦ {y | preorderIntScale B y = s}
  have hSA_fin : ∀ r, Finite (SA r) := fun r ↦ finite_setOf_preorderIntScale_eq A r
  have hSB_fin : ∀ s, Finite (SB s) := fun s ↦ finite_setOf_preorderIntScale_eq B s
  have hequiv : (Σ rs : Im, SA rs.1.1 × SB rs.1.2) ≃
      LatticePolytope.latticeSet (polarPreorderPolytope (A ⊕ₗ B)) m :=
    { toFun := fun ⟨⟨⟨r, s⟩, hrs⟩, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩ ↦
        ⟨ordinalShearIntEquiv A B (ordinalPair x y), by
          rw [mem_latticeSet_polarPreorderPolytope_iff (A ⊕ₗ B),
            preorderIntScale_ordinalShearIntEquiv, fstBlock_ordinalPair, sndBlock_ordinalPair,
            hx, hy]
          exact (hmemIm (r, s)).mp hrs⟩
      invFun := fun ⟨w, hw⟩ ↦
        let z := (ordinalShearIntEquiv A B).symm w
        ⟨⟨(preorderIntScale A (fstBlock z), preorderIntScale B (sndBlock z)),
          (hmemIm _).mpr <| by
            have hw' := (mem_latticeSet_polarPreorderPolytope_iff (A ⊕ₗ B)).mp hw
            have hsc := preorderIntScale_ordinalShearIntEquiv z
            rw [Equiv.apply_symm_apply] at hsc
            omega⟩,
         ⟨⟨fstBlock z, rfl⟩, ⟨sndBlock z, rfl⟩⟩⟩
      left_inv := fun ⟨⟨⟨r, s⟩, hrs⟩, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩ ↦ by
        suffices ∀ (z : (A ⊕ₗ B) → ℤ)
            (hz_mem : (preorderIntScale A (fstBlock z), preorderIntScale B (sndBlock z)) ∈ Im),
            z = ordinalPair x y →
              (⟨⟨(preorderIntScale A (fstBlock z), preorderIntScale B (sndBlock z)), hz_mem⟩,
                (⟨fstBlock z, rfl⟩, ⟨sndBlock z, rfl⟩)⟩ : Σ rs : Im, SA rs.1.1 × SB rs.1.2) =
                ⟨⟨(r, s), hrs⟩, (⟨x, hx⟩, ⟨y, hy⟩)⟩ from
          this _ _ (Equiv.symm_apply_apply _ _)
        rintro _ _ rfl
        dsimp only [fstBlock_ordinalPair, sndBlock_ordinalPair] at hx hy ⊢
        subst hx; subst hy; rfl
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext <| by
        simp only [ordinalPair_fstBlock_sndBlock, Equiv.apply_symm_apply] }
  rw [LatticePolytope.ehrCount_def, ← Nat.card_coe_set_eq, ← Nat.card_congr hequiv,
    Nat.card_sigma, Finset.sum_coe_sort Im (fun rs ↦ Nat.card (SA rs.1 × SB rs.2))]
  refine Finset.sum_congr rfl fun rs _ ↦ ?_
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    ← shellCount_eq_ncard_preorderIntScale A rs.1, ← shellCount_eq_ncard_preorderIntScale B rs.2]

private lemma shellSeries_of_isEmpty (E : Type*) [Preorder E] [IsEmpty E] :
    shellSeries E = 1 := by
  ext r
  rw [coeff_shellSeries]
  cases r with
  | zero => rw [shellCount_zero, Nat.cast_one, PowerSeries.coeff_zero_one]
  | succ n =>
    rw [shellCount_succ, ehrCount_polarPreorderPolytope_of_isEmpty E (n + 1),
      ehrCount_polarPreorderPolytope_of_isEmpty E n, Nat.sub_self, Nat.cast_zero,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]

/-- Formal Ehrhart series factorization for the ordinal sum of any two finite preorders `A` and
`B` (including empty factors):
$\mathrm{Ehr}_{A \oplus B}(X) = (1 - X)\,\mathrm{Ehr}_A(X)\,\mathrm{Ehr}_B(X)$. -/
theorem ehrhartSeries_polarPreorderPolytope_ordinalSum
    (A B : Type*) [Preorder A] [Preorder B] [Finite A] [Finite B] :
    LatticePolytope.ehrhartSeries (polarPreorderPolytope (A ⊕ₗ B)) =
      (1 - PowerSeries.X : PowerSeries ℝ) *
        LatticePolytope.ehrhartSeries (polarPreorderPolytope A) *
          LatticePolytope.ehrhartSeries (polarPreorderPolytope B) := by
  by_cases hA : Nonempty A
  · by_cases hB : Nonempty B
    · have hone : (PowerSeries.invOneSubPow ℝ 1).val = PowerSeries.mk (fun _ ↦ (1 : ℝ)) := by
        rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]; ext m; simp
      have hconv_ser : LatticePolytope.ehrhartSeries (polarPreorderPolytope (A ⊕ₗ B)) =
          shellSeries A * shellSeries B * (PowerSeries.invOneSubPow ℝ 1).val := by
        rw [hone]
        ext m
        rw [LatticePolytope.coeff_ehrhartSeries,
          ehrCount_polarPreorderPolytope_ordinalSum_eq_sum_shellCount A B m, Nat.cast_sum,
          PowerSeries.coeff_mul]
        have hanti : ∑ p ∈ Finset.antidiagonal m,
            PowerSeries.coeff p.1 (shellSeries A * shellSeries B) *
              PowerSeries.coeff p.2 (PowerSeries.mk fun _ : ℕ ↦ (1 : ℝ)) =
            ∑ k ∈ Finset.range (m + 1),
              ∑ rs ∈ Finset.antidiagonal k,
                (shellCount A rs.1 : ℝ) * (shellCount B rs.2 : ℝ) := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [PowerSeries.coeff_mk, mul_one, PowerSeries.coeff_mul]
          exact Finset.sum_congr rfl fun rs _ ↦ by rw [coeff_shellSeries, coeff_shellSeries]
        rw [hanti, ← Finset.sum_biUnion (by
          intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
          intro rs h₁ h₂
          exact hne ((Finset.mem_antidiagonal.mp h₁).symm.trans (Finset.mem_antidiagonal.mp h₂)))]
        have hset : (Finset.range (m + 1)).biUnion Finset.antidiagonal =
            (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
              (fun rs ↦ rs.1 + rs.2 ≤ m) := by
          ext ⟨r, s⟩
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal,
            Finset.mem_filter, Finset.mem_product]
          exact ⟨fun ⟨k, hk, hrs⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩,
            fun ⟨_, hrs⟩ ↦ ⟨r + s, by omega, rfl⟩⟩
        rw [hset]
        exact Finset.sum_congr rfl fun _ _ ↦ Nat.cast_mul _ _
      have hunit : (1 - PowerSeries.X : PowerSeries ℝ) *
          (PowerSeries.invOneSubPow ℝ 1).val = 1 := by
        have h := Units.inv_val (PowerSeries.invOneSubPow ℝ 1)
        rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ 1, pow_one] at h
      rw [hconv_ser, shellSeries_eq_one_sub_X_mul_ehrhartSeries A,
        shellSeries_eq_one_sub_X_mul_ehrhartSeries B]
      calc
        (1 - PowerSeries.X) * LatticePolytope.ehrhartSeries (polarPreorderPolytope A) *
            ((1 - PowerSeries.X) * LatticePolytope.ehrhartSeries (polarPreorderPolytope B)) *
            (PowerSeries.invOneSubPow ℝ 1).val
          = (1 - PowerSeries.X) * LatticePolytope.ehrhartSeries (polarPreorderPolytope A) *
              LatticePolytope.ehrhartSeries (polarPreorderPolytope B) *
              ((1 - PowerSeries.X) * (PowerSeries.invOneSubPow ℝ 1).val) := by ring
        _ = (1 - PowerSeries.X) * LatticePolytope.ehrhartSeries (polarPreorderPolytope A) *
              LatticePolytope.ehrhartSeries (polarPreorderPolytope B) := by rw [hunit, mul_one]
    · have : IsEmpty B := not_nonempty_iff.mp hB
      have hB1 : (1 - PowerSeries.X : PowerSeries ℝ) *
          LatticePolytope.ehrhartSeries (polarPreorderPolytope B) = 1 := by
        rw [← shellSeries_eq_one_sub_X_mul_ehrhartSeries B, shellSeries_of_isEmpty B]
      rw [ehrhartSeries_polarPreorderPolytope_congr (sumLexEmptyRightOrderIso A B)]
      calc
        LatticePolytope.ehrhartSeries (polarPreorderPolytope A)
          = LatticePolytope.ehrhartSeries (polarPreorderPolytope A) *
              ((1 - PowerSeries.X) * LatticePolytope.ehrhartSeries (polarPreorderPolytope B)) := by
            rw [hB1, mul_one]
        _ = (1 - PowerSeries.X) * LatticePolytope.ehrhartSeries (polarPreorderPolytope A) *
              LatticePolytope.ehrhartSeries (polarPreorderPolytope B) := by ring
  · have : IsEmpty A := not_nonempty_iff.mp hA
    have hA1 : (1 - PowerSeries.X : PowerSeries ℝ) *
        LatticePolytope.ehrhartSeries (polarPreorderPolytope A) = 1 := by
      rw [← shellSeries_eq_one_sub_X_mul_ehrhartSeries A, shellSeries_of_isEmpty A]
    rw [ehrhartSeries_polarPreorderPolytope_congr (sumLexEmptyLeftOrderIso A B), hA1, one_mul]

/-- **Athanasiadis–Chapoton Ordinal-Sum Product Formula**: for any finite preorders `A` and `B`,
the $h^*$-polynomial of the polar preorder polytope of their ordinal sum `A ⊕ₗ B` equals the
product of the $h^*$-polynomials of the two factors:
$h^*(\mathcal{R}_{A \oplus B}^\vee; X) = h^*(\mathcal{R}_A^\vee; X)\, h^*(\mathcal{R}_B^\vee; X)$.
-/
theorem hStarPoly_polarPreorderPolytope_ordinalSum
    (A B : Type*) [Preorder A] [Preorder B] [Finite A] [Finite B] :
    LatticePolytope.hStarPoly (polarPreorderPolytope (A ⊕ₗ B)) =
      LatticePolytope.hStarPoly (polarPreorderPolytope A) *
        LatticePolytope.hStarPoly (polarPreorderPolytope B) := by
  have := Fintype.ofFinite A; have := Fintype.ofFinite B
  have hdim : LatticePolytope.affineDim (polarPreorderPolytope (A ⊕ₗ B)) =
      Fintype.card A + Fintype.card B := by
    rw [affineDim_polarPreorderPolytope (A ⊕ₗ B), Fintype.card_congr ofLex, Fintype.card_sum]
  have hdeg : (LatticePolytope.hStarPoly (polarPreorderPolytope A) *
      LatticePolytope.hStarPoly (polarPreorderPolytope B)).natDegree ≤
        Fintype.card A + Fintype.card B :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_hStarPoly_polarPreorderPolytope_le A)
      (natDegree_hStarPoly_polarPreorderPolytope_le B))
  refine LatticePolytope.hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries hdim hdeg ?_
  rw [ehrhartSeries_polarPreorderPolytope_ordinalSum A B, Polynomial.coe_mul,
    ← one_sub_X_pow_mul_ehrhartSeries_polarPreorderPolytope A,
    ← one_sub_X_pow_mul_ehrhartSeries_polarPreorderPolytope B]
  have hexp : (Fintype.card A + Fintype.card B + 1) + 1 =
      (Fintype.card A + 1) + (Fintype.card B + 1) := by omega
  have hpow : (1 - PowerSeries.X : PowerSeries ℝ) ^ (Fintype.card A + Fintype.card B + 1) *
      (1 - PowerSeries.X) =
      (1 - PowerSeries.X) ^ (Fintype.card A + 1) *
        (1 - PowerSeries.X) ^ (Fintype.card B + 1) := by rw [← pow_succ, hexp, pow_add]
  calc
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (Fintype.card A + Fintype.card B + 1) *
        ((1 - PowerSeries.X) * LatticePolytope.ehrhartSeries (polarPreorderPolytope A) *
          LatticePolytope.ehrhartSeries (polarPreorderPolytope B))
      = ((1 - PowerSeries.X) ^ (Fintype.card A + Fintype.card B + 1) * (1 - PowerSeries.X)) *
          LatticePolytope.ehrhartSeries (polarPreorderPolytope A) *
          LatticePolytope.ehrhartSeries (polarPreorderPolytope B) := by ring
    _ = ((1 - PowerSeries.X) ^ (Fintype.card A + 1) *
          LatticePolytope.ehrhartSeries (polarPreorderPolytope A)) *
        ((1 - PowerSeries.X) ^ (Fintype.card B + 1) *
          LatticePolytope.ehrhartSeries (polarPreorderPolytope B)) := by rw [hpow]; ring

/-- Normalized-volume product formula for binary ordinal sums of finite preorders:
$\mathrm{Vol}_{\mathbb{Z}}(\mathcal{R}_{A \oplus B}^\vee) =
\mathrm{Vol}_{\mathbb{Z}}(\mathcal{R}_A^\vee)\,\mathrm{Vol}_{\mathbb{Z}}(\mathcal{R}_B^\vee)$. -/
theorem normalizedVolume_polarPreorderPolytope_ordinalSum
    (A B : Type*) [Preorder A] [Preorder B] [Fintype A] [Fintype B] :
    LatticePolytope.normalizedVolume (polarPreorderPolytope (A ⊕ₗ B)) =
      LatticePolytope.normalizedVolume (polarPreorderPolytope A) *
        LatticePolytope.normalizedVolume (polarPreorderPolytope B) := by
  rw [normalizedVolume_polarPreorderPolytope_eq_eval_one (A ⊕ₗ B),
    normalizedVolume_polarPreorderPolytope_eq_eval_one A,
    normalizedVolume_polarPreorderPolytope_eq_eval_one B,
    hStarPoly_polarPreorderPolytope_ordinalSum A B, Polynomial.eval_mul]

end MainProductTheorem

/-! ### Iterated ordinal-sum (`Σₗ`) product formulas -/

section IteratedProduct

private instance instFiniteSigmaLex {ι : Type*} [Finite ι] (E : ι → Type*) [∀ j, Finite (E j)] :
    Finite (Σₗ j : ι, E j) :=
  Finite.of_equiv (Σ j : ι, E j) toLex

/-- Iterated `Fin k`-indexed ordinal-sum factorization of $h^*(\mathcal{R}_\tau^\vee; X)$ for all
$k \in \mathbb{N}$. -/
theorem hStarPoly_polarPreorderPolytope_finSigmaLex
    (k : ℕ) (E : Fin k → Type*) [∀ j, Preorder (E j)] [∀ j, Finite (E j)] :
    LatticePolytope.hStarPoly (polarPreorderPolytope (Σₗ j : Fin k, E j)) =
      ∏ j : Fin k, LatticePolytope.hStarPoly (polarPreorderPolytope (E j)) := by
  induction k with
  | zero =>
    rw [hStarPoly_polarPreorderPolytope_of_isEmpty, Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    rw [hStarPoly_polarPreorderPolytope_congr (sigmaLexFinSuccOrderIso E),
      hStarPoly_polarPreorderPolytope_ordinalSum, ih (fun j ↦ E j.castSucc)]
    exact (Fin.prod_univ_castSucc
      fun j ↦ LatticePolytope.hStarPoly (polarPreorderPolytope (E j))).symm

/-- Iterated `Fin k`-indexed ordinal-sum factorization of normalized lattice volume for all
$k \in \mathbb{N}$. -/
theorem normalizedVolume_polarPreorderPolytope_finSigmaLex
    (k : ℕ) (E : Fin k → Type*) [∀ j, Preorder (E j)] [∀ j, Fintype (E j)] :
    LatticePolytope.normalizedVolume (polarPreorderPolytope (Σₗ j : Fin k, E j)) =
      ∏ j : Fin k, LatticePolytope.normalizedVolume (polarPreorderPolytope (E j)) := by
  rw [normalizedVolume_polarPreorderPolytope_eq_eval_one,
    hStarPoly_polarPreorderPolytope_finSigmaLex, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun j _ ↦
    (normalizedVolume_polarPreorderPolytope_eq_eval_one (E j)).symm

/-- Iterated ordinal-sum factorization of $h^*(\mathcal{R}_\tau^\vee; X)$ over any finite linearly
ordered index type `ι`. -/
theorem hStarPoly_polarPreorderPolytope_sigmaLex
    (ι : Type*) [Fintype ι] [LinearOrder ι] (E : ι → Type*)
    [∀ j, Preorder (E j)] [∀ j, Finite (E j)] :
    LatticePolytope.hStarPoly (polarPreorderPolytope (Σₗ j : ι, E j)) =
      ∏ j : ι, LatticePolytope.hStarPoly (polarPreorderPolytope (E j)) := by
  rw [hStarPoly_polarPreorderPolytope_congr (sigmaLexLinearOrderIsoFin ι E),
    hStarPoly_polarPreorderPolytope_finSigmaLex]
  exact (Fintype.orderIsoFinOfCardEq ι rfl).toEquiv.prod_comp
    (fun i ↦ LatticePolytope.hStarPoly (polarPreorderPolytope (E i)))

/-- Iterated ordinal-sum factorization of `LatticePolytope.normalizedVolume` over any finite
linearly ordered index type `ι`. -/
theorem normalizedVolume_polarPreorderPolytope_sigmaLex
    (ι : Type*) [Fintype ι] [LinearOrder ι] (E : ι → Type*)
    [∀ j, Preorder (E j)] [∀ j, Fintype (E j)] :
    LatticePolytope.normalizedVolume (polarPreorderPolytope (Σₗ j : ι, E j)) =
      ∏ j : ι, LatticePolytope.normalizedVolume (polarPreorderPolytope (E j)) := by
  rw [normalizedVolume_polarPreorderPolytope_eq_eval_one,
    hStarPoly_polarPreorderPolytope_sigmaLex, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun j _ ↦
    (normalizedVolume_polarPreorderPolytope_eq_eval_one (E j)).symm

end IteratedProduct

/-! ### Totally ordered equivalence classes, linear orders, and non-antisymmetric witness -/

section TotalEquivalenceClasses

/-- Explicit $h^*$-polynomial product $\prod_{j \in \iota} \sum_{r=0}^{d_j} X^r$ for an ordinal sum
of indiscrete equivalence classes of sizes $d_j$. -/
theorem hStarPoly_polarPreorderPolytope_indiscreteBlocks
    (ι : Type*) [Fintype ι] [LinearOrder ι] (d : ι → ℕ) :
    LatticePolytope.hStarPoly
      (polarPreorderPolytope (Σₗ j : ι, IndiscretePreorder (Fin (d j)))) =
    ∏ j : ι, ∑ r ∈ Finset.range (d j + 1), Polynomial.X ^ r := by
  rw [hStarPoly_polarPreorderPolytope_sigmaLex]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- Explicit normalized-volume product $\prod_{j \in \iota} (d_j + 1)$ for an ordinal sum of
indiscrete equivalence classes of sizes $d_j$. -/
theorem normalizedVolume_polarPreorderPolytope_indiscreteBlocks
    (ι : Type*) [Fintype ι] [LinearOrder ι] (d : ι → ℕ) :
    LatticePolytope.normalizedVolume
      (polarPreorderPolytope (Σₗ j : ι, IndiscretePreorder (Fin (d j)))) =
    ∏ j : ι, ((d j : ℝ) + 1) := by
  rw [normalizedVolume_polarPreorderPolytope_sigmaLex]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- Reordering the equivalence-class sizes by any permutation $\sigma \in \mathfrak{S}_\iota$ leaves
$h^*(\mathcal{R}_\tau^\vee; X)$ unchanged. -/
theorem hStarPoly_polarPreorderPolytope_indiscreteBlocks_perm
    (ι : Type*) [Finite ι] [LinearOrder ι] (d : ι → ℕ) (σ : Equiv.Perm ι) :
    LatticePolytope.hStarPoly
      (polarPreorderPolytope (Σₗ j : ι, IndiscretePreorder (Fin (d (σ j))))) =
    LatticePolytope.hStarPoly
      (polarPreorderPolytope (Σₗ j : ι, IndiscretePreorder (Fin (d j)))) := by
  have := Fintype.ofFinite ι
  rw [hStarPoly_polarPreorderPolytope_indiscreteBlocks,
    hStarPoly_polarPreorderPolytope_indiscreteBlocks]
  exact Equiv.prod_comp σ (fun j ↦ ∑ r ∈ Finset.range (d j + 1), (Polynomial.X : ℝ[X]) ^ r)

private instance instFiniteAntisymmetrization {E : Type*} [Preorder E] [Finite E] :
    Finite (Antisymmetrization E (· ≤ ·)) :=
  Finite.of_surjective (toAntisymmetrization (· ≤ ·)) Quot.exists_rep

/-- Direct product formula over the quotient poset `Antisymmetrization E (· ≤ ·)` for any finite
total preorder `(E, ≤)`. -/
theorem hStarPoly_polarPreorderPolytope_of_total_prod
    (E : Type*) [Preorder E] [Finite E] [Std.Total (· ≤ · : E → E → Prop)]
    [Fintype (Antisymmetrization E (· ≤ ·))] :
    LatticePolytope.hStarPoly (polarPreorderPolytope E) =
      ∏ c : Antisymmetrization E (· ≤ ·),
        ∑ r ∈ Finset.range (Nat.card (EquivClassFiber E c) + 1), Polynomial.X ^ r := by
  let lin : LinearOrder (Antisymmetrization E (· ≤ ·)) := antisymmetrizationLinearOrder E
  rw [hStarPoly_polarPreorderPolytope_congr (totalQuotientSigmaLexOrderIso E),
    @hStarPoly_polarPreorderPolytope_sigmaLex (Antisymmetrization E (· ≤ ·)) _ lin
      (EquivClassFiber E) _ _]
  exact Finset.prod_congr rfl fun c _ ↦ hStarPoly_polarPreorderPolytope_equivClassFiber c

/-- Intrinsic quotient enumeration formula for any finite total preorder `(E, ≤)`: enumerating the
linearly ordered quotient poset `Antisymmetrization E (· ≤ ·)` as $c_0 < \cdots < c_{k-1}$ expresses
both $h^*(\mathcal{R}_\tau^\vee; X)$ and $\mathrm{Vol}_{\mathbb{Z}}(\mathcal{R}_\tau^\vee)$ as
products over the equivalence-class sizes $d_j = |E_{c_j}|$. -/
theorem hStarPoly_polarPreorderPolytope_of_total
    (E : Type*) [Preorder E] [Fintype E] [Std.Total (· ≤ · : E → E → Prop)] :
    ∃ (k : ℕ) (e : Fin k ≃o Antisymmetrization E (· ≤ ·)),
      LatticePolytope.hStarPoly (polarPreorderPolytope E) =
        (∏ j : Fin k,
          ∑ r ∈ Finset.range (Nat.card (EquivClassFiber E (e j)) + 1), Polynomial.X ^ r) ∧
      LatticePolytope.normalizedVolume (polarPreorderPolytope E) =
        ∏ j : Fin k, ((Nat.card (EquivClassFiber E (e j)) : ℝ) + 1) := by
  have fq : Fintype (Antisymmetrization E (· ≤ ·)) := Fintype.ofFinite _
  let lin : LinearOrder (Antisymmetrization E (· ≤ ·)) := antisymmetrizationLinearOrder E
  let k : ℕ := Fintype.card (Antisymmetrization E (· ≤ ·))
  let e : Fin k ≃o Antisymmetrization E (· ≤ ·) :=
    @Fintype.orderIsoFinOfCardEq (Antisymmetrization E (· ≤ ·)) lin fq k rfl
  have hh : LatticePolytope.hStarPoly (polarPreorderPolytope E) =
      ∏ j : Fin k,
        ∑ r ∈ Finset.range (Nat.card (EquivClassFiber E (e j)) + 1), Polynomial.X ^ r := by
    rw [hStarPoly_polarPreorderPolytope_of_total_prod E]
    exact (e.toEquiv.prod_comp
      (fun c ↦ ∑ r ∈ Finset.range (Nat.card (EquivClassFiber E c) + 1), Polynomial.X ^ r)).symm
  refine ⟨k, e, hh, ?_⟩
  rw [normalizedVolume_polarPreorderPolytope_eq_eval_one E, hh, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_finsetSum]
  simp [add_comm]

/-- For any finite linear order `E` of cardinality $d$, the $h^*$-polynomial of its polar preorder
polytope is $(1 + X)^d$. -/
theorem hStarPoly_polarPreorderPolytope_of_linearOrder (E : Type*) [LinearOrder E] [Fintype E] :
    LatticePolytope.hStarPoly (polarPreorderPolytope E) =
      (1 + Polynomial.X) ^ Fintype.card E := by
  let e : E ≃o (Σₗ _i : E, Unit) :=
    { toFun := fun i ↦ toLex ⟨i, ()⟩
      invFun := fun p ↦ (ofLex p).1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by cases p with | h sp => rcases sp with ⟨i, ⟨⟩⟩; rfl
      map_rel_iff' := @fun i j ↦ by
        change Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·)) (⟨i, ()⟩ : Σ _ : E, Unit)
          ⟨j, ()⟩ ↔ i ≤ j
        rw [Sigma.lex_iff]
        refine ⟨?_, fun hij ↦ ?_⟩
        · rintro (hlt | ⟨heq, _⟩)
          · exact hlt.le
          · exact heq.le
        · rcases hij.lt_or_eq with hlt | rfl
          · exact Or.inl hlt
          · exact Or.inr ⟨rfl, le_rfl⟩ }
  rw [hStarPoly_polarPreorderPolytope_congr e, hStarPoly_polarPreorderPolytope_sigmaLex]
  simp [hStarPoly_polarPreorderPolytope_of_unique]

/-- For any finite linear order `E` of cardinality $d$, the normalized lattice volume of its polar
preorder polytope is $2^d$. -/
theorem normalizedVolume_polarPreorderPolytope_of_linearOrder
    (E : Type*) [LinearOrder E] [Fintype E] :
    LatticePolytope.normalizedVolume (polarPreorderPolytope E) = 2 ^ Fintype.card E := by
  rw [normalizedVolume_polarPreorderPolytope_eq_eval_one E,
    hStarPoly_polarPreorderPolytope_of_linearOrder E]
  norm_num

/-- Non-degenerate intended-domain witness on a genuine non-antisymmetric 5-element preorder
`IndiscretePreorder (Fin 2) ⊕ₗ IndiscretePreorder (Fin 3)` with two nontrivial equivalence classes
of sizes $2$ and $3$: it is strictly non-antisymmetric, has
$h^*(\mathcal{R}_\tau^\vee; X) = (1 + X + X^2)(1 + X + X^2 + X^3)$, and has normalized volume $12$.
-/
theorem two_three_indiscrete_ordinalSum_witness :
    let E := IndiscretePreorder (Fin 2) ⊕ₗ IndiscretePreorder (Fin 3)
    (∃ x y : E, x ≠ y ∧ x ≤ y ∧ y ≤ x) ∧
      LatticePolytope.hStarPoly (polarPreorderPolytope E) =
        (1 + Polynomial.X + Polynomial.X ^ 2) *
          (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) ∧
      LatticePolytope.normalizedVolume (polarPreorderPolytope E) = 12 := by
  refine ⟨⟨Sum.inlₗ ((IndiscretePreorder.of (Fin 2)) 0),
    Sum.inlₗ ((IndiscretePreorder.of (Fin 2)) 1), ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    have h01 : (0 : Fin 2) = 1 := Sum.inl.inj (ofLex_inj.mp h)
    exact absurd h01 (by decide)
  · exact Sum.Lex.inl_le_inl_iff.mpr (indiscretePreorder_le _ _)
  · exact Sum.Lex.inl_le_inl_iff.mpr (indiscretePreorder_le _ _)
  · rw [hStarPoly_polarPreorderPolytope_ordinalSum,
      hStarPoly_polarPreorderPolytope_indiscretePreorder,
      hStarPoly_polarPreorderPolytope_indiscretePreorder, Fintype.card_fin, Fintype.card_fin]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  · rw [normalizedVolume_polarPreorderPolytope_ordinalSum,
      normalizedVolume_polarPreorderPolytope_indiscretePreorder,
      normalizedVolume_polarPreorderPolytope_indiscretePreorder,
      Fintype.card_fin, Fintype.card_fin]
    norm_num

end TotalEquivalenceClasses

/-! ### Opposite-conjecture reductions and combinatorial statistic problem -/

section DiscussionAndConjectures

private instance instFiniteOrderDual {α : Type*} [Finite α] : Finite αᵒᵈ :=
  Finite.of_equiv α OrderDual.toDual

/-- Closure of `Order.PolarPreorderOppositeConjectureFor` under binary ordinal sums of finite
preorders. -/
theorem PolarPreorderOppositeConjectureFor.ordinalSum
    {A B : Type*} [Preorder A] [Preorder B] [Finite A] [Finite B]
    (hA : PolarPreorderOppositeConjectureFor A) (hB : PolarPreorderOppositeConjectureFor B) :
    PolarPreorderOppositeConjectureFor (A ⊕ₗ B) := by
  rw [polarPreorderOppositeConjectureFor_iff] at hA hB ⊢
  rw [hStarPoly_polarPreorderPolytope_congr (orderDualSumLexOrderIso A B),
    hStarPoly_polarPreorderPolytope_ordinalSum A B,
    hStarPoly_polarPreorderPolytope_ordinalSum Bᵒᵈ Aᵒᵈ, hA, hB, mul_comm]

/-- Closure of `Order.PolarPreorderOppositeConjectureFor` under finite linearly ordered iterated
ordinal sums. -/
theorem PolarPreorderOppositeConjectureFor.sigmaLex
    {ι : Type*} [Finite ι] [LinearOrder ι] {E : ι → Type*}
    [∀ j, Preorder (E j)] [∀ j, Finite (E j)]
    (hE : ∀ j, PolarPreorderOppositeConjectureFor (E j)) :
    PolarPreorderOppositeConjectureFor (Σₗ j : ι, E j) := by
  have := Fintype.ofFinite ι
  rw [polarPreorderOppositeConjectureFor_iff,
    hStarPoly_polarPreorderPolytope_congr (orderDualSigmaLexOrderIso E),
    hStarPoly_polarPreorderPolytope_sigmaLex, hStarPoly_polarPreorderPolytope_sigmaLex]
  rw [← OrderDual.toDual.prod_comp
    (fun k : ιᵒᵈ ↦ LatticePolytope.hStarPoly (polarPreorderPolytope (E (OrderDual.ofDual k))ᵒᵈ))]
  exact Finset.prod_congr rfl fun j _ ↦ polarPreorderOppositeConjectureFor_iff.mp (hE j)

/-- A preorder `E` is indecomposable under ordinal sum if it is not order-isomorphic to the binary
ordinal sum `Fin (a + 1) ⊕ₗ Fin (b + 1)` of two finite nonempty preorders. -/
def IsOrdinalSumIndecomposable (E : Type*) [Preorder E] : Prop :=
  ¬ ∃ (a b : ℕ) (pA : Preorder (Fin (a + 1))) (pB : Preorder (Fin (b + 1))),
    Nonempty (@OrderIso E (Fin (a + 1) ⊕ₗ Fin (b + 1)) _ (@Sum.Lex.preorder _ _ pA pB).toLE)

/-- Definitional characterization of `Order.IsOrdinalSumIndecomposable`. -/
theorem isOrdinalSumIndecomposable_def (E : Type*) [Preorder E] :
    IsOrdinalSumIndecomposable E =
      ¬ ∃ (a b : ℕ) (pA : Preorder (Fin (a + 1))) (pB : Preorder (Fin (b + 1))),
        Nonempty (@OrderIso E (Fin (a + 1) ⊕ₗ Fin (b + 1)) _
          (@Sum.Lex.preorder _ _ pA pB).toLE) := rfl

/-- Every single-equivalence-class preorder (`∀ i j, i ≤ j`) is indecomposable under ordinal sum.
-/
theorem isOrdinalSumIndecomposable_of_forall_le {E : Type*} [Preorder E]
    (hE : ∀ i j : E, i ≤ j) : IsOrdinalSumIndecomposable E := by
  rintro ⟨a, b, pA, pB, ⟨e⟩⟩
  have hle : (@Sum.Lex.preorder _ _ pA pB).toLE.le (Sum.inrₗ 0) (Sum.inlₗ 0) := by
    have h := RelIso.map_rel_iff e |>.mpr
      (hE (e.toEquiv.symm (Sum.inrₗ 0)) (e.toEquiv.symm (Sum.inlₗ 0)))
    change (@Sum.Lex.preorder _ _ pA pB).toLE.le
      (e.toEquiv (e.toEquiv.symm (Sum.inrₗ 0)))
      (e.toEquiv (e.toEquiv.symm (Sum.inlₗ 0))) at h
    rwa [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h
  exact @Sum.Lex.not_inr_le_inl _ _ pA.toLE pB.toLE 0 0 hle

/-- Negative witness on `Fin 2`: the $2$-element chain `Fin 2` ($0 < 1$) is decomposable as
`Fin 1 ⊕ₗ Fin 1`, hence is not `Order.IsOrdinalSumIndecomposable`. -/
theorem not_isOrdinalSumIndecomposable_fin_two : ¬ IsOrdinalSumIndecomposable (Fin 2) := by
  rw [isOrdinalSumIndecomposable_def, not_not]
  refine ⟨0, 0, inferInstance, inferInstance, ⟨{
    toFun := fun i ↦ if i = 0 then Sum.inlₗ 0 else Sum.inrₗ 0
    invFun := fun s ↦ match ofLex s with | Sum.inl _ => 0 | Sum.inr _ => 1
    left_inv := fun i ↦ by fin_cases i <;> rfl
    right_inv := fun s ↦ by
      cases s with | h sx =>
      rcases sx with a | b
      · fin_cases a; rfl
      · fin_cases b; rfl
    map_rel_iff' := @fun i j ↦ by fin_cases i <;> fin_cases j <;> simp }⟩⟩

/-- Reduction of the **Athanasiadis–Chapoton Opposite-Preorder Conjecture** to ordinal-sum
indecomposable finite preorders via the ordinal-sum product formula and strong induction on ground
set cardinality. -/
theorem athanasiadisChapotonOppositeConjecture_iff_forall_indecomposable :
    AthanasiadisChapotonOppositeConjecture ↔
      ∀ (n : ℕ) (p : Preorder (Fin n)),
        @IsOrdinalSumIndecomposable (Fin n) p → @PolarPreorderOppositeConjectureFor (Fin n) p := by
  rw [athanasiadisChapotonOppositeConjecture_iff]
  refine ⟨fun h n p _ ↦ h n p, fun hind n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p
    by_cases h_ind : @IsOrdinalSumIndecomposable (Fin n) p
    · exact hind n p h_ind
    · rw [isOrdinalSumIndecomposable_def] at h_ind
      push Not at h_ind
      obtain ⟨a, b, pA, pB, ⟨e⟩⟩ := h_ind
      have hcard : n = (a + 1) + (b + 1) := by
        simpa [Fintype.card_sum] using Fintype.card_congr (e.toEquiv.trans ofLex)
      have hA : @PolarPreorderOppositeConjectureFor (Fin (a + 1)) pA :=
        ih (a + 1) (by omega) pA
      have hB : @PolarPreorderOppositeConjectureFor (Fin (b + 1)) pB :=
        ih (b + 1) (by omega) pB
      exact (@polarPreorderOppositeConjectureFor_congr (Fin n)
        (Fin (a + 1) ⊕ₗ Fin (b + 1)) p (@Sum.Lex.preorder _ _ pA pB) e).mpr
        (@PolarPreorderOppositeConjectureFor.ordinalSum _ _ pA pB _ _ hA hB)

/-- Every finite total preorder (`Std.Total (· ≤ ·)`) unconditionally satisfies
`Order.PolarPreorderOppositeConjectureFor` under standard Lean axioms, since its quotient poset
is a finite linear order and every equivalence-class fiber is self-dual. -/
theorem polarPreorderOppositeConjectureFor_of_total
    (E : Type*) [Preorder E] [Finite E] [Std.Total (· ≤ · : E → E → Prop)] :
    PolarPreorderOppositeConjectureFor E := by
  let lin : LinearOrder (Antisymmetrization E (· ≤ ·)) := antisymmetrizationLinearOrder E
  exact (polarPreorderOppositeConjectureFor_congr (totalQuotientSigmaLexOrderIso E)).mpr
    (@PolarPreorderOppositeConjectureFor.sigmaLex (Antisymmetrization E (· ≤ ·)) _ lin
      (EquivClassFiber E) _ _ polarPreorderOppositeConjectureFor_equivClassFiber)

/-- For any finite linearly ordered family of indiscrete equivalence classes of sizes
$d : \iota \to \mathbb{N}$, the combinatorial word model `Order.TotalQuotientWord d` with statistic
`Order.totalQuotientStat` directly generates $h^*(\mathcal{R}_\tau^\vee; X)$. -/
theorem hStarPoly_indiscreteBlocks_eq_sum_totalQuotientStat
    {ι : Type*} [Fintype ι] [LinearOrder ι] (d : ι → ℕ) :
    LatticePolytope.hStarPoly
      (polarPreorderPolytope (Σₗ j : ι, IndiscretePreorder (Fin (d j)))) =
    ∑ w : TotalQuotientWord d, (Polynomial.X : ℝ[X]) ^ totalQuotientStat w := by
  rw [hStarPoly_polarPreorderPolytope_indiscreteBlocks, sum_X_pow_totalQuotientStat]

/-- Formal statement of the open functorial combinatorial $h^*$-interpretation problem for polar
preorder polytopes: existence of a finite combinatorial object assignment $\mathcal{W}(n, \tau)$
and statistic $\mathrm{stat}_{n, \tau} : \mathcal{W}(n, \tau) \to \{0, \dots, n\}$ on finite
preorders whose generating polynomial equals $h^*(\mathcal{R}_\tau^\vee; X)$, with functorial
ground-set relabeling bijections preserving $\mathrm{stat}$ and natural Cartesian-product
factorization under ordinal sum adding the factor statistics. -/
def ExistsCombinatorialHStarInterpretation : Prop :=
  ∃ (W : ∀ n : ℕ, Preorder (Fin n) → Type)
    (instFin : ∀ (n : ℕ) (p : Preorder (Fin n)), Fintype (W n p))
    (stat : ∀ (n : ℕ) (p : Preorder (Fin n)), W n p → ℕ)
    (mapIso : ∀ {n₁ n₂ : ℕ} (p₁ : Preorder (Fin n₁)) (p₂ : Preorder (Fin n₂)),
      @OrderIso (Fin n₁) (Fin n₂) p₁.toLE p₂.toLE → (W n₁ p₁ ≃ W n₂ p₂)),
    (∀ (n : ℕ) (p : Preorder (Fin n)) (w : W n p), stat n p w ≤ n) ∧
    (∀ (n : ℕ) (p : Preorder (Fin n)),
      LatticePolytope.hStarPoly (@polarPreorderPolytope (Fin n) p) =
        @Finset.sum (W n p) ℝ[X] _ (@Finset.univ (W n p) (instFin n p))
          (fun w ↦ Polynomial.X ^ stat n p w)) ∧
    (∀ {n₁ n₂ : ℕ} (p₁ : Preorder (Fin n₁)) (p₂ : Preorder (Fin n₂))
      (e : @OrderIso (Fin n₁) (Fin n₂) p₁.toLE p₂.toLE) (w : W n₁ p₁),
        stat n₂ p₂ (mapIso p₁ p₂ e w) = stat n₁ p₁ w) ∧
    (∀ (n : ℕ) (p : Preorder (Fin n)),
      mapIso p p (@OrderIso.refl (Fin n) p.toLE) = Equiv.refl (W n p)) ∧
    (∀ {n₁ n₂ n₃ : ℕ} (p₁ : Preorder (Fin n₁)) (p₂ : Preorder (Fin n₂))
      (p₃ : Preorder (Fin n₃))
      (e₁₂ : @OrderIso (Fin n₁) (Fin n₂) p₁.toLE p₂.toLE)
      (e₂₃ : @OrderIso (Fin n₂) (Fin n₃) p₂.toLE p₃.toLE),
        mapIso p₁ p₃ (RelIso.trans e₁₂ e₂₃) = (mapIso p₁ p₂ e₁₂).trans (mapIso p₂ p₃ e₂₃)) ∧
    (∀ (n₁ n₂ : ℕ) (p₁ : Preorder (Fin n₁)) (p₂ : Preorder (Fin n₂)),
      let pSum : Preorder (Fin (n₁ + n₂)) :=
        @Preorder.lift (Fin (n₁ + n₂)) (Fin n₁ ⊕ₗ Fin n₂)
          (@Sum.Lex.preorder _ _ p₁ p₂) (toLex ∘ finSumFinEquiv.symm)
      ∃ eProd : W (n₁ + n₂) pSum ≃ W n₁ p₁ × W n₂ p₂,
        ∀ w : W (n₁ + n₂) pSum,
          stat (n₁ + n₂) pSum w =
            stat n₁ p₁ (eProd w).1 + stat n₂ p₂ (eProd w).2)

/-- Definitional characterization of `Order.ExistsCombinatorialHStarInterpretation`. -/
theorem existsCombinatorialHStarInterpretation_def :
    ExistsCombinatorialHStarInterpretation =
      ∃ (W : ∀ n : ℕ, Preorder (Fin n) → Type)
        (instFin : ∀ (n : ℕ) (p : Preorder (Fin n)), Fintype (W n p))
        (stat : ∀ (n : ℕ) (p : Preorder (Fin n)), W n p → ℕ)
        (mapIso : ∀ {n₁ n₂ : ℕ} (p₁ : Preorder (Fin n₁)) (p₂ : Preorder (Fin n₂)),
          @OrderIso (Fin n₁) (Fin n₂) p₁.toLE p₂.toLE → (W n₁ p₁ ≃ W n₂ p₂)),
        (∀ (n : ℕ) (p : Preorder (Fin n)) (w : W n p), stat n p w ≤ n) ∧
        (∀ (n : ℕ) (p : Preorder (Fin n)),
          LatticePolytope.hStarPoly (@polarPreorderPolytope (Fin n) p) =
            @Finset.sum (W n p) ℝ[X] _ (@Finset.univ (W n p) (instFin n p))
              (fun w ↦ Polynomial.X ^ stat n p w)) ∧
        (∀ {n₁ n₂ : ℕ} (p₁ : Preorder (Fin n₁)) (p₂ : Preorder (Fin n₂))
          (e : @OrderIso (Fin n₁) (Fin n₂) p₁.toLE p₂.toLE) (w : W n₁ p₁),
            stat n₂ p₂ (mapIso p₁ p₂ e w) = stat n₁ p₁ w) ∧
        (∀ (n : ℕ) (p : Preorder (Fin n)),
          mapIso p p (@OrderIso.refl (Fin n) p.toLE) = Equiv.refl (W n p)) ∧
        (∀ {n₁ n₂ n₃ : ℕ} (p₁ : Preorder (Fin n₁)) (p₂ : Preorder (Fin n₂))
          (p₃ : Preorder (Fin n₃))
          (e₁₂ : @OrderIso (Fin n₁) (Fin n₂) p₁.toLE p₂.toLE)
          (e₂₃ : @OrderIso (Fin n₂) (Fin n₃) p₂.toLE p₃.toLE),
            mapIso p₁ p₃ (RelIso.trans e₁₂ e₂₃) = (mapIso p₁ p₂ e₁₂).trans (mapIso p₂ p₃ e₂₃)) ∧
        (∀ (n₁ n₂ : ℕ) (p₁ : Preorder (Fin n₁)) (p₂ : Preorder (Fin n₂)),
          let pSum : Preorder (Fin (n₁ + n₂)) :=
            @Preorder.lift (Fin (n₁ + n₂)) (Fin n₁ ⊕ₗ Fin n₂)
              (@Sum.Lex.preorder _ _ p₁ p₂) (toLex ∘ finSumFinEquiv.symm)
          ∃ eProd : W (n₁ + n₂) pSum ≃ W n₁ p₁ × W n₂ p₂,
            ∀ w : W (n₁ + n₂) pSum,
              stat (n₁ + n₂) pSum w =
                stat n₁ p₁ (eProd w).1 + stat n₂ p₂ (eProd w).2) := rfl

/-- Any combinatorial interpretation satisfying `Order.ExistsCombinatorialHStarInterpretation`
implies coefficientwise nonnegativity of $h^*(\mathcal{R}_\tau^\vee; X)$ for all finite preorders.
-/
theorem coeff_hStarPoly_nonneg_of_existsCombinatorialHStarInterpretation
    (h : ExistsCombinatorialHStarInterpretation) (E : Type*) [Preorder E] [Finite E] (j : ℕ) :
    0 ≤ (LatticePolytope.hStarPoly (polarPreorderPolytope E)).coeff j := by
  rw [existsCombinatorialHStarInterpretation_def] at h
  rcases h with ⟨W, instFin, stat, _, _, hgen, _, _, _, _⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin E
  let p : Preorder (Fin n) := Preorder.lift e.symm
  let eIso : @OrderIso E (Fin n) _ p.toLE :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b; simp }
  rw [@hStarPoly_polarPreorderPolytope_congr E (Fin n) _ p eIso, hgen n p,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun w _ ↦ ?_
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

end DiscussionAndConjectures

end Papers.arxiv_2609_28507
