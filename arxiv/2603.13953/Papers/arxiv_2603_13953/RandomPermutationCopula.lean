module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Blaž Mojškerc,
   Nik Stopar, "Random discrete copulas", arXiv:2603.13953, https://arxiv.org/abs/2603.13953,
   DOI: https://doi.org/10.1016/j.fss.2026.110101. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13953.CheckerboardBilinear
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Random Discrete Copulas Induced by Permutations

Uniform random discrete copulas induced by permutations as a discrete random field `X_k` over
`\Delta_k`, exact point-mass laws via four-block bijections on `Equiv.Perm (Fin k)`, the `10 × 10`
permutation example, exact mean, second moment, and variance of `X_k(u, v)` via Vandermonde's
identity, and shift invariance of rectangle volume laws under standard Lean axioms.

* `permCopulaMeasure`, `randomPermCopula`: uniform measure on `\mathcal{P}_k` and field `X_k`.
* `permLevelSet`, `card_permLevelSet_of_bounds`, `cast_card_permLevelSet_of_bounds`: level sets
  `L_{ij\ell}` and exact binomial/factorial counting formulas.
* `intInvFactorial`, `prob_randomPermCopula_eq`, `examplePermTen`: point-mass law and example.
* `sum_choose_permLevelSet`, `sum_mul_choose_permLevelSet`, `expected_randomPermCopula`,
  `secondMoment_randomPermCopula`, `variance_randomPermCopula`: Vandermonde sums and moments.
* `permRectLevelSet`, `card_permRectLevelSet_eq`, `prob_meshRectVol_randomPermCopula_eq`:
  rectangle level sets and shift invariance (Section 3, Proposition 3.2, Example 3.3, Theorem 3.4,
  and Proposition 3.5 of `Random_discrete_copulas_revision_2.tex`, `arXiv:2603.13953v3`).
-/

public section
noncomputable section
namespace Papers.arxiv_2603_13953
open Finset Function MeasureTheory ProbabilityTheory

/-! ### 1. Uniform Measure on `\mathcal{P}_k` and Random Discrete Copula `X_k` -/

private def permCopulaFinset (k : ℕ) [NeZero k] : Finset (DiscreteCopula k) :=
  Finset.univ.map ⟨discreteCopulaPerm k, discreteCopulaPerm_injective k⟩
private lemma coe_permCopulaFinset (k : ℕ) [NeZero k] :
    (permCopulaFinset k : Set (DiscreteCopula k)) = permDiscreteCopulaSet k := by
  ext C; simp [permCopulaFinset, permDiscreteCopulaSet_def]
/-- Uniform probability measure on `\mathcal{P}_k` (`permDiscreteCopulaSet k`). -/
def permCopulaMeasure (k : ℕ) [NeZero k] : Measure (DiscreteCopula k) :=
  uniformOn (permDiscreteCopulaSet k)
/-- Definitional unfolding of `permCopulaMeasure`. -/
theorem permCopulaMeasure_def (k : ℕ) [NeZero k] :
    permCopulaMeasure k = ProbabilityTheory.uniformOn (permDiscreteCopulaSet k) := (rfl)
/-- `permCopulaMeasure k` is a probability measure on `DiscreteCopula k`. -/
instance instIsProbabilityMeasurePermCopulaMeasure (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (permCopulaMeasure k) :=
  isProbabilityMeasure_uniformOn (finite_permDiscreteCopulaSet k)
    (nonempty_permDiscreteCopulaSet k)
/-- Pushforward of `Equiv.Perm.uniformMeasure (Fin k)` along `discreteCopulaPerm k`. -/
theorem map_discreteCopulaPerm_uniformMeasure (k : ℕ) [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))] :
    (Equiv.Perm.uniformMeasure (Fin k)).map (discreteCopulaPerm k) = permCopulaMeasure k := by
  rw [Equiv.Perm.uniformMeasure_def, permCopulaMeasure_def, permDiscreteCopulaSet_def]
  exact (Set.BijOn.mk (fun x _ ↦ Set.mem_range_self x) (discreteCopulaPerm_injective k).injOn
    fun _ ⟨π, hπ⟩ ↦ ⟨π, trivial, hπ⟩).map_uniformOn
/-- Real probability of `{C | P C}` under `permCopulaMeasure k` as a permutation count ratio. -/
theorem permCopulaMeasure_real_setOf (k : ℕ) [NeZero k] (P : DiscreteCopula k → Prop)
    [DecidablePred P] : (permCopulaMeasure k).real {C | P C} =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ P (discreteCopulaPerm k π)).card : ℝ) /
        (k.factorial : ℝ) := by
  classical
  have hinter : (permCopulaFinset k : Set (DiscreteCopula k)) ∩ {C | P C} =
      ((permCopulaFinset k |>.filter P) : Set (DiscreteCopula k)) := by ext C; simp
  rw [measureReal_def, permCopulaMeasure_def, ← coe_permCopulaFinset,
    ← uniformOn_inter_self (permCopulaFinset k).finite_toSet, hinter, uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _), ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp [permCopulaFinset, Finset.filter_map, Fintype.card_perm]
/-- Every function on `DiscreteCopula k` is integrable with respect to `permCopulaMeasure k`. -/
theorem integrable_permCopulaMeasure {k : ℕ} [NeZero k] {E : Type*} [SeminormedAddGroup E]
    (f : DiscreteCopula k → E) : Integrable f (permCopulaMeasure k) := by
  rw [permCopulaMeasure_def, ← coe_permCopulaFinset]; exact Finset.integrable_uniformOn_finset _ f
/-- Integration against `permCopulaMeasure k` equals the uniform average over `Perm (Fin k)`. -/
theorem integral_permCopulaMeasure {k : ℕ} [NeZero k] (f : DiscreteCopula k → ℝ) :
    ∫ C, f C ∂permCopulaMeasure k =
      (k.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin k), f (discreteCopulaPerm k π) := by
  rw [permCopulaMeasure_def, ← coe_permCopulaFinset, Finset.integral_uniformOn_finset,
    smul_eq_mul, permCopulaFinset, Finset.card_map, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, Finset.sum_map]; rfl
private lemma memLp_permCopulaMeasure {k : ℕ} [NeZero k] (f : DiscreteCopula k → ℝ) :
    MemLp f 2 (permCopulaMeasure k) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    (integrable_permCopulaMeasure fun C ↦ f C ^ 2)
/-- The **random discrete copula induced by a permutation** `X_k(u, v)(C) = C(u, v)`. -/
def randomPermCopula (k : ℕ) [NeZero k] (u v : unitInterval) (C : DiscreteCopula k) : ℝ :=
  C.evalMesh u v
/-- Unapplied definitional equality for `randomPermCopula`. -/
theorem randomPermCopula_def (k : ℕ) [NeZero k] (u v : unitInterval) :
    randomPermCopula k u v = fun C ↦ C.evalMesh u v := (rfl)
/-- Pointwise evaluation of `randomPermCopula`. -/
@[simp] theorem randomPermCopula_apply (k : ℕ) [NeZero k] (u v : unitInterval)
    (C : DiscreteCopula k) : randomPermCopula k u v C = C.evalMesh u v := (rfl)
/-- Evaluation of `randomPermCopula` at `(copulaGridPoint k i, copulaGridPoint k j)`. -/
theorem randomPermCopula_copulaGridPoint (k : ℕ) [NeZero k] (i j : Fin (k + 1))
    (C : DiscreteCopula k) :
    randomPermCopula k (copulaGridPoint k i) (copulaGridPoint k j) C = C i j := by
  simp [randomPermCopula_apply]
/-- Almost everywhere under `permCopulaMeasure k`, `randomPermCopula k u v` lies in `\delta_k`. -/
theorem ae_randomPermCopula_mem_discreteGrid (k : ℕ) [NeZero k] (u v : unitInterval) :
    ∀ᵐ C ∂permCopulaMeasure k,
      randomPermCopula k u v C ∈ Set.image Subtype.val (discreteGrid k) := by
  have hadd := uniformOn_compl (permDiscreteCopulaSet k) (finite_permDiscreteCopulaSet k)
    (nonempty_permDiscreteCopulaSet k)
  rw [uniformOn_self (finite_permDiscreteCopulaSet k) (nonempty_permDiscreteCopulaSet k),
    ← permCopulaMeasure_def] at hadd
  have hsupp : permCopulaMeasure k (permDiscreteCopulaSet k)ᶜ = 0 :=
    (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)
  refine ae_iff.mpr (measure_mono_null (s := {C | randomPermCopula k u v C ∉ _})
    (t := (permDiscreteCopulaSet k)ᶜ) (fun C hC hmem ↦ ?_) hsupp)
  rw [permDiscreteCopulaSet_def] at hmem; obtain ⟨π, rfl⟩ := hmem
  obtain ⟨t, ht, heq⟩ := discreteCopulaPerm_evalMesh_mem_discreteGrid k π u v
  exact hC ⟨t, ht, heq.symm⟩

/-! ### 2. Block Bijection, Permutation Level Sets `L_{ij\ell}`, and Counting Formulas -/

private lemma choose_mul_fac {n r m : ℕ} (hr : r ≤ n) (hm : n - r = m) :
    n.choose r * r.factorial * m.factorial = n.factorial :=
  hm ▸ Nat.choose_mul_factorial_mul_factorial hr
private lemma card_equiv_of_card_eq {α β : Type*} [Finite α] [Finite β] {n : ℕ}
    (hα : Nat.card α = n) (hβ : Nat.card β = n) : Nat.card (α ≃ β) = n.factorial := by
  rw [Nat.card_congr (Equiv.equivCongr (Finite.equivFinOfCardEq hα) (Finite.equivFinOfCardEq hβ)),
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
private lemma card_filter_ico_fin {k : ℕ} (p₁ p₂ : Fin (k + 1)) :
    (Finset.univ.filter fun a : Fin k ↦ (p₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (p₂ : ℕ)).card =
      (p₂ : ℕ) - (p₁ : ℕ) := by
  rw [Finset.card_bij
    (s := Finset.univ.filter fun a : Fin k ↦ (p₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (p₂ : ℕ))
    (t := Finset.Ico (p₁ : ℕ) (p₂ : ℕ)) (fun a _ ↦ (a : ℕ))
    (fun _ ha ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp ha).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2.trans_le (Nat.le_of_lt_succ p₂.isLt)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩), Nat.card_Ico]
private lemma card_filter_lt_fin {k i : ℕ} (hi : i ≤ k) :
    (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i).card = i := by
  simpa using card_filter_ico_fin (0 : Fin (k + 1)) ⟨i, Nat.lt_succ_of_le hi⟩
private lemma block_quadrant_cards {k : ℕ} (I J : Finset (Fin k)) (π : Equiv.Perm (Fin k)) {ℓ : ℕ}
    (hℓ : (I.filter fun a ↦ π a ∈ J).card = ℓ) :
    ℓ ≤ I.card ∧ ℓ ≤ J.card ∧ I.card + J.card ≤ k + ℓ ∧
      (I.filter fun a ↦ π a ∉ J).card = I.card - ℓ ∧
      ((Finset.univ \ I).filter fun a ↦ π a ∈ J).card = J.card - ℓ ∧
      ((Finset.univ \ I).filter fun a ↦ π a ∉ J).card = k + ℓ - I.card - J.card := by
  have hI := Finset.card_filter_add_card_filter_not (s := I) (fun a ↦ π a ∈ J)
  have hJ1 : (I.filter (π · ∈ J)).card = (J.filter (π.symm · ∈ I)).card := by
    rw [← Finset.card_map π.toEmbedding]; congr 1; ext b; simp [and_comm]
  have hJ2 : ((Finset.univ \ I).filter (π · ∈ J)).card = (J.filter (π.symm · ∉ I)).card := by
    rw [← Finset.card_map π.toEmbedding]; congr 1; ext b; simp [and_comm]
  have hJ := Finset.card_filter_add_card_filter_not (s := J) (fun b ↦ π.symm b ∈ I)
  have hIc : ((Finset.univ \ I).filter (π · ∈ J)).card +
      ((Finset.univ \ I).filter (π · ∉ J)).card = k - I.card := by
    rw [Finset.card_filter_add_card_filter_not,
      Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
  have hIk : I.card ≤ k := by simpa using Finset.card_le_univ I
  omega
private def restrictEquiv {X Y : Type*} {p : X → Prop} {q : Y → Prop} (f : X ≃ Y)
    (hf : ∀ x, q (f x) ↔ p x) : {x : X // p x} ≃ {y : Y // q y} :=
  ⟨fun x ↦ ⟨f x.1, (hf x.1).mpr x.2⟩, fun y ↦ ⟨f.symm y.1, (hf _).mp (by simpa using y.2)⟩,
    fun x ↦ by ext; simp, fun y ↦ by ext; simp⟩
private def equivSplitPred {X Y : Type*} (p : X → Prop) (q : Y → Prop)
    [DecidablePred p] [DecidablePred q] : {f : X ≃ Y // ∀ x, q (f x) ↔ p x} ≃
      ({x : X // p x} ≃ {y : Y // q y}) × ({x : X // ¬p x} ≃ {y : Y // ¬q y}) :=
  ⟨fun f ↦ (restrictEquiv f.1 f.2, restrictEquiv f.1 fun x ↦ not_congr (f.2 x)),
    fun e ↦ ⟨(Equiv.sumCompl p).symm.trans ((Equiv.sumCongr e.1 e.2).trans (Equiv.sumCompl q)),
      fun x ↦ by by_cases hp : p x <;> [simp [hp, (e.1 ⟨x, hp⟩).2]; simp [hp, (e.2 ⟨x, hp⟩).2]]⟩,
    fun f ↦ by ext x; by_cases hp : p x <;> simp [restrictEquiv, hp],
    fun e ↦ by refine Prod.ext ?_ ?_ <;> (ext x; simp [restrictEquiv])⟩
private lemma card_filter_perm_block {k : ℕ} (I J : Finset (Fin k)) {ℓ : ℕ} :
    (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦
      (I.filter fun a ↦ π a ∈ J).card = ℓ).card =
      I.card.choose ℓ * J.card.choose ℓ * ℓ.factorial * (k - J.card).choose (I.card - ℓ) *
        (I.card - ℓ).factorial * (k - I.card).choose (J.card - ℓ) * (J.card - ℓ).factorial *
        (k + ℓ - I.card - J.card).factorial := by
  classical
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ (I.filter fun a ↦ π a ∈ J).card = ℓ
  by_cases hb : ℓ ≤ I.card ∧ ℓ ≤ J.card ∧ I.card + J.card ≤ k + ℓ
  · obtain ⟨hℓI, hℓJ, hIJ⟩ := hb
    let P := J.powersetCard ℓ ×ˢ (Finset.univ \ J).powersetCard (I.card - ℓ)
    let U (π : Equiv.Perm (Fin k)) := I.map π.toEmbedding
    let g (π : Equiv.Perm (Fin k)) := (U π ∩ J, U π \ J)
    have hUcard (π : Equiv.Perm (Fin k)) : (U π ∩ J).card = (I.filter (π · ∈ J)).card := by
      rw [← Finset.card_map π.symm.toEmbedding]; congr 1; ext x; simp [U]
    have hmaps : ∀ π ∈ S, g π ∈ P := fun π hπ ↦ by
      have hc : (U π ∩ J).card = ℓ := (hUcard π).trans (Finset.mem_filter.mp hπ).2
      have hs := Finset.card_inter_add_card_sdiff (U π) J; rw [Finset.card_map] at hs
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc⟩,
        Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
          (Finset.mem_sdiff.mp hx).2⟩, by dsimp only [g]; omega⟩⟩
    have hfib : ∀ p ∈ P, (S.filter fun π ↦ g π = p).card =
        I.card.factorial * (k - I.card).factorial := by
      rintro ⟨B, C⟩ hp; obtain ⟨hB, hC⟩ := Finset.mem_product.mp hp
      obtain ⟨hBJ, hBc⟩ := Finset.mem_powersetCard.mp hB
      obtain ⟨hCJ, hCc⟩ := Finset.mem_powersetCard.mp hC
      have hdJ := Finset.disjoint_left.mpr fun x hxB hxC ↦
        (Finset.mem_sdiff.mp (hCJ hxC)).2 (hBJ hxB)
      have hBCcard : (B ∪ C).card = I.card := by
        rw [Finset.card_union_of_disjoint hdJ, hBc, hCc]; omega
      have hfeq : (S.filter fun π ↦ g π = (B, C)) =
          Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ ∀ x, π x ∈ B ∪ C ↔ x ∈ I := by
        ext π; simp only [S, g, Finset.mem_filter, Finset.mem_univ, true_and, ← hUcard]
        refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun hBC ↦ ?_⟩
        · have hu : B ∪ C = U π := Finset.ext fun y ↦ by
            rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2]; simp only [mem_union, mem_inter,
              mem_sdiff]; tauto
          simp [hu, U]
        · have hu : U π = B ∪ C := Finset.ext fun y ↦ ⟨fun hy ↦ by
            rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩; exact (hBC x).mpr hx,
            fun hy ↦ Finset.mem_map.mpr ⟨π.symm y, (hBC _).mp (by simpa using hy), by simp⟩⟩
          have h1 : U π ∩ J = B := by
            rw [hu]; ext y; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, hyJ⟩ ↦ h.resolve_right fun hyC ↦ (Finset.mem_sdiff.mp (hCJ hyC)).2 hyJ,
              fun hyB ↦ ⟨Or.inl hyB, hBJ hyB⟩⟩
          have h2 : U π \ J = C := by
            rw [hu]; ext y; simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨h, hyJ⟩ ↦ h.resolve_left fun hyB ↦ hyJ (hBJ hyB),
              fun hyC ↦ ⟨Or.inr hyC, (Finset.mem_sdiff.mp (hCJ hyC)).2⟩⟩
          exact ⟨h1.symm ▸ hBc, Prod.ext h1 h2⟩
      have hcompl (T : Finset (Fin k)) : Nat.card {x : Fin k // x ∉ T} = k - T.card := by
        rw [Nat.card_congr (Equiv.subtypeEquivRight fun x ↦
            ⟨fun hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩,
              fun hx ↦ (Finset.mem_sdiff.mp hx).2⟩), Nat.card_eq_fintype_card, Fintype.card_coe,
          Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
      rw [hfeq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Nat.card_congr (equivSplitPred (· ∈ I) (· ∈ B ∪ C)), Nat.card_prod,
        card_equiv_of_card_eq (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])
          (by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hBCcard]),
        card_equiv_of_card_eq (hcompl I) (by rw [hcompl (B ∪ C), hBCcard])]
    change S.card = _; rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    simp_rw [← Finset.card_eq_sum_ones]; rw [Finset.sum_congr rfl hfib, Finset.sum_const]
    simp only [smul_eq_mul, P, Finset.card_product, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← Nat.choose_mul_factorial_mul_factorial hℓI,
      ← choose_mul_fac (n := k - I.card) (r := J.card - ℓ)
        (m := k + ℓ - I.card - J.card) (by omega) (by omega)]; ring
  · have hemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun π hπ ↦
      let q := block_quadrant_cards I J π (Finset.mem_filter.mp hπ).2; hb ⟨q.1, q.2.1, q.2.2.1⟩
    have hJk : J.card ≤ k := by simpa using Finset.card_le_univ J
    change S.card = _; rw [hemp, Finset.card_empty]
    by_cases h1 : ℓ ≤ I.card; swap; · simp [Nat.choose_eq_zero_of_lt (not_le.mp h1)]
    by_cases h2 : ℓ ≤ J.card; swap; · simp [Nat.choose_eq_zero_of_lt (not_le.mp h2)]
    simp [Nat.choose_eq_zero_of_lt (show k - J.card < I.card - ℓ by omega)]
/-- Level set `L_{ij\ell}` of permutations mapping `ℓ` of the first `i` indices below `j`. -/
def permLevelSet (k : ℕ) (i j ℓ : ℕ) : Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun π ↦
    (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card = ℓ
/-- Definitional unfolding of `permLevelSet`. -/
theorem permLevelSet_def (k : ℕ) (i j ℓ : ℕ) : permLevelSet k i j ℓ = Finset.univ.filter fun π ↦
    (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card = ℓ := (rfl)
/-- Membership characterization for `permLevelSet`. -/
@[simp] theorem mem_permLevelSet_iff {k i j ℓ : ℕ} {π : Equiv.Perm (Fin k)} :
    π ∈ permLevelSet k i j ℓ ↔
      (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card = ℓ := by
  simp [permLevelSet_def]
/-- Characterization of `permLevelSet` via `discreteCopulaPerm k π i j = copulaGridPoint k ℓ`. -/
theorem mem_permLevelSet_iff_discreteCopulaPerm {k : ℕ} [NeZero k]
    (i j ℓ : Fin (k + 1)) (π : Equiv.Perm (Fin k)) :
    π ∈ permLevelSet k i j ℓ ↔ discreteCopulaPerm k π i j = (copulaGridPoint k ℓ : ℝ) := by
  rw [mem_permLevelSet_iff, discreteCopulaPerm_apply, coe_copulaGridPoint,
    div_left_inj₀ (Nat.cast_ne_zero.mpr (NeZero.ne k)), Nat.cast_inj]
/-- Four-quadrant cardinalities and index bounds for any `π ∈ permLevelSet k i j ℓ`. -/
theorem quadrant_cards_of_mem_permLevelSet {k i j ℓ : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    {π : Equiv.Perm (Fin k)} (hπ : π ∈ permLevelSet k i j ℓ) :
    ℓ ≤ i ∧ ℓ ≤ j ∧ i + j ≤ k + ℓ ∧
      (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card = ℓ ∧
      (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ j ≤ (π a : ℕ)).card = i - ℓ ∧
      (Finset.univ.filter fun a : Fin k ↦ i ≤ (a : ℕ) ∧ (π a : ℕ) < j).card = j - ℓ ∧
      (Finset.univ.filter fun a : Fin k ↦ i ≤ (a : ℕ) ∧ j ≤ (π a : ℕ)).card = k + ℓ - i - j := by
  have hc0 := mem_permLevelSet_iff.mp hπ
  have q := block_quadrant_cards (univ.filter fun a : Fin k ↦ (a : ℕ) < i)
    (univ.filter fun b : Fin k ↦ (b : ℕ) < j) π (ℓ := ℓ) (by rw [← hc0]; congr 1; ext a; simp)
  rw [card_filter_lt_fin hi, card_filter_lt_fin hj] at q
  refine ⟨q.1, q.2.1, q.2.2.1, hc0, ?_, ?_, ?_⟩
  · convert q.2.2.2.1 using 2; ext a; simp [not_lt]
  · convert q.2.2.2.2.1 using 2; ext a; simp [not_lt]
  · convert q.2.2.2.2.2 using 2; ext a; simp [not_lt]
/-- Outside `max 0 (i + j - k) ≤ ℓ ≤ min i j`, `permLevelSet k i j ℓ` is empty. -/
theorem permLevelSet_eq_empty_of_not_bounds {k i j ℓ : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (hb : ¬ (ℓ ≤ i ∧ ℓ ≤ j ∧ i + j ≤ k + ℓ)) : permLevelSet k i j ℓ = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hπ ↦
    let q := quadrant_cards_of_mem_permLevelSet hi hj hπ; hb ⟨q.1, q.2.1, q.2.2.1⟩
/-- **Four-block binomial cardinality formula** for `permLevelSet k i j ℓ`. -/
theorem card_permLevelSet_of_bounds {k i j ℓ : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    (permLevelSet k i j ℓ).card = i.choose ℓ * j.choose ℓ * ℓ.factorial *
      (k - j).choose (i - ℓ) * (i - ℓ).factorial * (k - i).choose (j - ℓ) *
      (j - ℓ).factorial * (k + ℓ - i - j).factorial := by
  let I := Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i
  let J := Finset.univ.filter fun b : Fin k ↦ (b : ℕ) < j
  have heq : permLevelSet k i j ℓ =
      Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ (I.filter fun a ↦ π a ∈ J).card = ℓ := by
    ext π; simp only [permLevelSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j) =
      I.filter (π · ∈ J) by ext a; simp [I, J]]
  rw [heq, card_filter_perm_block I J, card_filter_lt_fin hi, card_filter_lt_fin hj]
/-- Natural-number factorial identity for `(permLevelSet k i j ℓ).card`. -/
theorem card_permLevelSet_mul_denominators {k i j ℓ : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : i + j ≤ k + ℓ) :
    (permLevelSet k i j ℓ).card *
        ((i - ℓ).factorial * (j - ℓ).factorial * (k + ℓ - i - j).factorial * ℓ.factorial) =
      i.factorial * j.factorial * (k - i).factorial * (k - j).factorial := by
  rw [card_permLevelSet_of_bounds hi hj, ← choose_mul_fac hℓi rfl, ← choose_mul_fac hℓj rfl,
    ← choose_mul_fac (n := k - i) (r := j - ℓ) (m := k + ℓ - i - j) (by omega) (by omega),
    ← choose_mul_fac (n := k - j) (r := i - ℓ) (m := k + ℓ - i - j) (by omega) (by omega)]
  ring
/-- Within the Fréchet–Hoeffding index bounds, `permLevelSet k i j ℓ` has positive cardinality. -/
theorem card_permLevelSet_pos_of_bounds {k i j ℓ : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : i + j ≤ k + ℓ) : 0 < (permLevelSet k i j ℓ).card :=
  Nat.pos_of_ne_zero fun h0 ↦ (by positivity :
    0 < i.factorial * j.factorial * (k - i).factorial * (k - j).factorial).ne <| by
      simpa [h0] using (card_permLevelSet_mul_denominators hi hj hℓi hℓj hij).symm
/-- Real simplified factorial ratio for `(permLevelSet k i j ℓ).card`. -/
theorem cast_card_permLevelSet_of_bounds {k i j ℓ : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : i + j ≤ k + ℓ) : ((permLevelSet k i j ℓ).card : ℝ) =
      (i.factorial * j.factorial * (k - i).factorial * (k - j).factorial : ℝ) /
        ((i - ℓ).factorial * (j - ℓ).factorial *
          (k + ℓ - i - j).factorial * ℓ.factorial : ℝ) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast card_permLevelSet_mul_denominators hi hj hℓi hℓj hij
/-- Binomial-product form `(permLevelSet k i j ℓ).card = j! (k - j)! C(i, ℓ) C(k - i, j - ℓ)`. -/
theorem card_permLevelSet_eq_mul_choose {k i j ℓ : ℕ} (hi : i ≤ k) (hj : j ≤ k) (hℓj : ℓ ≤ j) :
    (permLevelSet k i j ℓ).card =
      j.factorial * (k - j).factorial * (i.choose ℓ * (k - i).choose (j - ℓ)) := by
  rw [card_permLevelSet_of_bounds hi hj]
  by_cases hℓi : ℓ ≤ i; swap; · simp [Nat.choose_eq_zero_of_lt (not_le.mp hℓi)]
  by_cases hij : i + j ≤ k + ℓ
  · rw [← choose_mul_fac hℓj rfl,
      ← choose_mul_fac (n := k - j) (r := i - ℓ) (m := k + ℓ - i - j) (by omega) (by omega)]; ring
  · simp [Nat.choose_eq_zero_of_lt (show k - j < i - ℓ by omega),
      Nat.choose_eq_zero_of_lt (show k - i < j - ℓ by omega)]

/-! ### 3. Point-Mass Distribution of `X_k(u, v)` and Concrete `10 × 10` Block Example -/

/-- Reciprocal integer factorial `1 / m!`, equal to `0` for `m < 0`. -/
def intInvFactorial (m : ℤ) : ℝ := if m < 0 then 0 else ((m.toNat).factorial : ℝ)⁻¹
/-- Definitional unfolding of `intInvFactorial`. -/
theorem intInvFactorial_def (m : ℤ) :
    intInvFactorial m = if m < 0 then 0 else ((m.toNat).factorial : ℝ)⁻¹ := (rfl)
/-- `intInvFactorial m` vanishes for `m < 0`. -/
@[simp] theorem intInvFactorial_of_neg {m : ℤ} (hm : m < 0) : intInvFactorial m = 0 := by
  simp [intInvFactorial_def, hm]
/-- On natural casts `(n : ℤ)`, `intInvFactorial` equals `(n.factorial : ℝ)⁻¹`. -/
@[simp] theorem intInvFactorial_natCast (n : ℕ) :
    intInvFactorial (n : ℤ) = (n.factorial : ℝ)⁻¹ := by simp [intInvFactorial_def]
private lemma prob_randomPermCopula_eq_card_permLevelSet {k : ℕ} [NeZero k]
    {u v t : unitInterval} (ht : t ∈ discreteGrid k) :
    (permCopulaMeasure k).real {C | randomPermCopula k u v C = (t : ℝ)} =
      ((permLevelSet k (gridVertexIndex k u : ℕ) (gridVertexIndex k v : ℕ)
        (gridVertexIndex k t : ℕ)).card : ℝ) / (k.factorial : ℝ) := by
  classical rw [permCopulaMeasure_real_setOf]; congr 2; congr 1; ext π
  simp only [mem_filter, mem_univ, true_and, mem_permLevelSet_iff_discreteCopulaPerm]
  rw [randomPermCopula_apply, DiscreteCopula.evalMesh_def, copulaGridPoint_gridVertexIndex ht]
/-- **Point-mass distribution of `X_k(u, v)` (index form)** via `gridVertexIndex`. -/
theorem prob_randomPermCopula_eq_index {k : ℕ} [NeZero k] {u v t : unitInterval}
    (ht : t ∈ discreteGrid k) :
    let i : ℕ := gridVertexIndex k u; let j : ℕ := gridVertexIndex k v
    let ℓ : ℕ := gridVertexIndex k t
    (permCopulaMeasure k).real {C | randomPermCopula k u v C = (t : ℝ)} =
      ((i.factorial * j.factorial * (k - i).factorial * (k - j).factorial : ℝ) /
        (k.factorial : ℝ)) * intInvFactorial ((i : ℤ) - ℓ) * intInvFactorial ((j : ℤ) - ℓ) *
        intInvFactorial ((k : ℤ) - i - j + ℓ) * ((ℓ.factorial : ℝ)⁻¹) := by
  intro i j ℓ; have hi : i ≤ k := Nat.le_of_lt_succ (gridVertexIndex k u).isLt
  have hj : j ≤ k := Nat.le_of_lt_succ (gridVertexIndex k v).isLt
  rw [prob_randomPermCopula_eq_card_permLevelSet ht]
  by_cases hb : ℓ ≤ i ∧ ℓ ≤ j ∧ i + j ≤ k + ℓ
  · obtain ⟨hℓi, hℓj, hij⟩ := hb
    rw [cast_card_permLevelSet_of_bounds hi hj hℓi hℓj hij,
      show ((i : ℤ) - ℓ) = ((i - ℓ : ℕ) : ℤ) by omega,
      show ((j : ℤ) - ℓ) = ((j - ℓ : ℕ) : ℤ) by omega,
      show ((k : ℤ) - i - j + ℓ) = ((k + ℓ - i - j : ℕ) : ℤ) by omega]
    simp only [intInvFactorial_natCast]; field_simp
  · rw [permLevelSet_eq_empty_of_not_bounds hi hj hb, Finset.card_empty, Nat.cast_zero, zero_div]
    by_cases hℓi : ℓ ≤ i; swap; · simp [intInvFactorial_of_neg (show (i : ℤ) - ℓ < 0 by omega)]
    by_cases hℓj : ℓ ≤ j; swap; · simp [intInvFactorial_of_neg (show (j : ℤ) - ℓ < 0 by omega)]
    simp [intInvFactorial_of_neg (show (k : ℤ) - i - j + ℓ < 0 by omega)]
/-- **Point-mass distribution of `X_k(u, v)`**: unified formula under `intInvFactorial`. -/
theorem prob_randomPermCopula_eq {k : ℕ} [NeZero k] {u v t : unitInterval}
    (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) (ht : t ∈ discreteGrid k) :
    (permCopulaMeasure k).real {C | randomPermCopula k u v C = (t : ℝ)} =
      ((⌊(k : ℝ) * u⌋₊.factorial * ⌊(k : ℝ) * v⌋₊.factorial *
          ⌊(k : ℝ) * (1 - (u : ℝ))⌋₊.factorial *
          ⌊(k : ℝ) * (1 - (v : ℝ))⌋₊.factorial : ℝ) / (k.factorial : ℝ)) *
        intInvFactorial ⌊(k : ℝ) * ((u : ℝ) - t)⌋ * intInvFactorial ⌊(k : ℝ) * ((v : ℝ) - t)⌋ *
        intInvFactorial ⌊(k : ℝ) * (1 - (u : ℝ) - v + t)⌋ *
        ((⌊(k : ℝ) * t⌋₊.factorial : ℝ)⁻¹) := by
  have hn {w : unitInterval} (hw : w ∈ discreteGrid k) :
      ⌊(k : ℝ) * (1 - (w : ℝ))⌋₊ = k - (gridVertexIndex k w : ℕ) := by
    rw [mul_sub, mul_one, mul_coe_eq_gridVertexIndex hw,
      ← Nat.cast_sub (Nat.le_of_lt_succ (gridVertexIndex k w).isLt), Nat.floor_natCast]
  have hfl {r : ℝ} {z : ℤ} (h : r = z) : ⌊r⌋ = z := h ▸ Int.floor_intCast z
  have hku := mul_coe_eq_gridVertexIndex hu; have hkv := mul_coe_eq_gridVertexIndex hv
  have hkt := mul_coe_eq_gridVertexIndex ht
  rw [prob_randomPermCopula_eq_index ht, hn hu, hn hv,
    hfl (z := (gridVertexIndex k u : ℤ) - (gridVertexIndex k t : ℤ)) (by push_cast; linarith),
    hfl (z := (gridVertexIndex k v : ℤ) - (gridVertexIndex k t : ℤ)) (by push_cast; linarith),
    hfl (z := (k : ℤ) - (gridVertexIndex k u : ℤ) - (gridVertexIndex k v : ℤ) +
      (gridVertexIndex k t : ℤ)) (by push_cast; linarith)]
  simp only [coe_gridVertexIndex]
private lemma grid_bounds_iff {k : ℕ} [NeZero k] {u v t : unitInterval}
    (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) (ht : t ∈ discreteGrid k) :
    ((gridVertexIndex k t : ℕ) ≤ (gridVertexIndex k u : ℕ) ∧
        (gridVertexIndex k t : ℕ) ≤ (gridVertexIndex k v : ℕ) ∧
        (gridVertexIndex k u : ℕ) + (gridVertexIndex k v : ℕ) ≤ k + (gridVertexIndex k t : ℕ)) ↔
      max 0 ((u : ℝ) + v - 1) ≤ (t : ℝ) ∧ (t : ℝ) ≤ min (u : ℝ) v := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hku := mul_coe_eq_gridVertexIndex hu; have hkv := mul_coe_eq_gridVertexIndex hv
  have hkt := mul_coe_eq_gridVertexIndex ht; rw [max_le_iff, le_min_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨unitInterval.nonneg t, ?_⟩,
      by nlinarith [(Nat.cast_le (α := ℝ)).mpr h1],
      by nlinarith [(Nat.cast_le (α := ℝ)).mpr h2]⟩,
    fun ⟨⟨_, hlow⟩, htu, htv⟩ ↦ ⟨(Nat.cast_le (α := ℝ)).mp (by nlinarith),
      (Nat.cast_le (α := ℝ)).mp (by nlinarith),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; nlinarith)⟩⟩
  nlinarith [(by exact_mod_cast h3 :
    ((gridVertexIndex k u : ℕ) + (gridVertexIndex k v : ℕ) : ℝ) ≤ k + (gridVertexIndex k t : ℕ))]
/-- Natural-factorial point-mass formula when `max 0 (u + v - 1) ≤ t ≤ min u v`. -/
theorem prob_randomPermCopula_of_mem_Icc {k : ℕ} [NeZero k] {u v t : unitInterval}
    (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) (ht : t ∈ discreteGrid k)
    (hlow : max 0 ((u : ℝ) + v - 1) ≤ (t : ℝ)) (hhigh : (t : ℝ) ≤ min (u : ℝ) v) :
    let i : ℕ := gridVertexIndex k u; let j : ℕ := gridVertexIndex k v
    let ℓ : ℕ := gridVertexIndex k t
    (permCopulaMeasure k).real {C | randomPermCopula k u v C = (t : ℝ)} =
      (i.factorial * j.factorial * (k - i).factorial * (k - j).factorial : ℝ) /
        (k.factorial * (i - ℓ).factorial * (j - ℓ).factorial *
          (k + ℓ - i - j).factorial * ℓ.factorial : ℝ) := by
  intro i j ℓ; obtain ⟨hℓi, hℓj, hij⟩ := (grid_bounds_iff hu hv ht).mpr ⟨hlow, hhigh⟩
  rw [prob_randomPermCopula_eq_card_permLevelSet ht,
    cast_card_permLevelSet_of_bounds (Nat.le_of_lt_succ (gridVertexIndex k u).isLt)
      (Nat.le_of_lt_succ (gridVertexIndex k v).isLt) hℓi hℓj hij, div_div]; congr 1
  change ((i - ℓ).factorial * (j - ℓ).factorial * (k + ℓ - i - j).factorial * ℓ.factorial : ℝ) *
    k.factorial = _; ring
/-- Support bound: `\mathbb{P}[X_k(u, v) = t] > 0` iff `max 0 (u + v - 1) ≤ t ≤ min u v`. -/
theorem prob_randomPermCopula_pos_iff {k : ℕ} [NeZero k] {u v t : unitInterval}
    (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) (ht : t ∈ discreteGrid k) :
    0 < (permCopulaMeasure k).real {C | randomPermCopula k u v C = (t : ℝ)} ↔
      max 0 ((u : ℝ) + v - 1) ≤ (t : ℝ) ∧ (t : ℝ) ≤ min (u : ℝ) v := by
  rw [prob_randomPermCopula_eq_card_permLevelSet ht, ← grid_bounds_iff hu hv ht,
    div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos k)), Nat.cast_pos]
  have hi : (gridVertexIndex k u : ℕ) ≤ k := Nat.le_of_lt_succ (gridVertexIndex k u).isLt
  have hj : (gridVertexIndex k v : ℕ) ≤ k := Nat.le_of_lt_succ (gridVertexIndex k v).isLt
  refine ⟨fun hpos ↦ ?_, fun ⟨hℓi, hℓj, hij⟩ ↦ card_permLevelSet_pos_of_bounds hi hj hℓi hℓj hij⟩
  have q := quadrant_cards_of_mem_permLevelSet hi hj (Finset.card_pos.mp hpos).choose_spec
  exact ⟨q.1, q.2.1, q.2.2.1⟩
/-- Nonvanishing of `\mathbb{P}[X_k(u, v) = t]` when `max 0 (u + v - 1) ≤ t ≤ min u v`. -/
theorem prob_randomPermCopula_ne_zero_of_mem_Icc {k : ℕ} [NeZero k] {u v t : unitInterval}
    (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) (ht : t ∈ discreteGrid k)
    (hlow : max 0 ((u : ℝ) + v - 1) ≤ (t : ℝ)) (hhigh : (t : ℝ) ≤ min (u : ℝ) v) :
    (permCopulaMeasure k).real {C | randomPermCopula k u v C = (t : ℝ)} ≠ 0 :=
  ((prob_randomPermCopula_pos_iff hu hv ht).mpr ⟨hlow, hhigh⟩).ne'
/-- Exact vanishing `\mathbb{P}[X_k(u, v) = t] = 0` when `t < u + v - 1` or `min u v < t`. -/
theorem prob_randomPermCopula_eq_zero_of_outside {k : ℕ} [NeZero k] {u v t : unitInterval}
    (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) (ht : t ∈ discreteGrid k)
    (hout : (t : ℝ) < (u : ℝ) + v - 1 ∨ min (u : ℝ) v < (t : ℝ)) :
    (permCopulaMeasure k).real {C | randomPermCopula k u v C = (t : ℝ)} = 0 := by
  by_contra hne; obtain ⟨hlow, hhigh⟩ := (prob_randomPermCopula_pos_iff hu hv ht).mp
    (lt_of_le_of_ne measureReal_nonneg (Ne.symm hne))
  rcases hout with hlt | hgt <;> linarith [le_max_right 0 ((u : ℝ) + v - 1)]
/-- Concrete `10`-element permutation `![2, 6, 1, 9, 4, 8, 0, 3, 5, 7]` in `L_{4, 5, 2}`. -/
def examplePermTen : Equiv.Perm (Fin 10) :=
  ⟨![2, 6, 1, 9, 4, 8, 0, 3, 5, 7], ![6, 2, 0, 7, 4, 8, 1, 9, 5, 3], by decide, by decide⟩
/-- Pointwise vector evaluation of `examplePermTen`. -/
@[simp] theorem examplePermTen_apply (a : Fin 10) :
    examplePermTen a = (![2, 6, 1, 9, 4, 8, 0, 3, 5, 7] : Fin 10 → Fin 10) a := (rfl)
/-- `examplePermTen` belongs to `permLevelSet 10 4 5 2`. -/
theorem examplePermTen_mem_permLevelSet : examplePermTen ∈ permLevelSet 10 4 5 2 := by
  rw [mem_permLevelSet_iff]; decide
/-- Action of `examplePermTen` on `{0, 2}`, `{1, 3}`, `{4, 6, 7}`, and `{5, 8, 9}`. -/
theorem examplePermTen_block_images :
    Finset.image examplePermTen ({0, 2} : Finset (Fin 10)) = {1, 2} ∧
      Finset.image examplePermTen ({1, 3} : Finset (Fin 10)) = {6, 9} ∧
      Finset.image examplePermTen ({4, 6, 7} : Finset (Fin 10)) = {0, 3, 4} ∧
      Finset.image examplePermTen ({5, 8, 9} : Finset (Fin 10)) = {5, 7, 8} := by decide
/-- At mesh vertex `(4 / 10, 5 / 10)`, `discreteCopulaPerm 10 examplePermTen` equals `2 / 10`. -/
theorem discreteCopulaPerm_examplePermTen_four_five :
    discreteCopulaPerm 10 examplePermTen 4 5 = 2 / 10 := by
  simpa [coe_copulaGridPoint] using (mem_permLevelSet_iff_discreteCopulaPerm (k := 10) 4 5 2 _).mp
    examplePermTen_mem_permLevelSet

/-! ### 4. Expectation, Second Moment, and Variance of `X_k(u, v)` via Vandermonde's Identity -/

private lemma sum_Icc_succ (m : ℕ) (f : ℕ → ℕ) :
    (∑ ℓ ∈ Finset.Icc 1 m, f ℓ) = ∑ s ∈ Finset.range m, f (s + 1) :=
  Finset.sum_bij (fun ℓ _ ↦ ℓ - 1)
    (fun _ hℓ ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hℓ; omega))
    (fun _ h₁ _ h₂ _ ↦ by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
    (fun s hs ↦ ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩,
      by omega⟩) (fun _ hℓ ↦ congrArg f (by have := Finset.mem_Icc.mp hℓ; omega))
private lemma sum_range_succ_eq_Icc (m : ℕ) (f : ℕ → ℕ) (h0 : f 0 = 0) :
    (∑ x ∈ Finset.range (m + 1), f x) = ∑ x ∈ Finset.Icc 1 m, f x := by
  have hr : range (m + 1) = insert 0 (Icc 1 m) := by ext x; simp [mem_Icc]; omega
  rw [hr, Finset.sum_insert (by simp), h0, zero_add]
private lemma vandermonde_range_min {a b c m : ℕ} (hm1 : min (a + 1) (c + 1) ≤ m)
    (hm2 : m ≤ c + 1) :
    (∑ s ∈ Finset.range m, a.choose s * b.choose (c - s)) = (a + b).choose c := by
  have hpad : (∑ s ∈ Finset.range m, a.choose s * b.choose (c - s)) =
      ∑ s ∈ Finset.range (c + 1), a.choose s * b.choose (c - s) :=
    Finset.sum_subset (Finset.range_mono hm2) fun s hs hnot ↦ by
      have hs1 := Finset.mem_range.mp hs; have hs2 := not_lt.mp (mt Finset.mem_range.mpr hnot)
      simp [Nat.choose_eq_zero_of_lt (show a < s by omega)]
  rw [hpad, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
private lemma choose_mul_eq_mul_choose_pred {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    n.choose s * s = n * (n - 1).choose (s - 1) := by
  have hid := Nat.add_one_mul_choose_eq (n - 1) (s - 1)
  rw [show n - 1 + 1 = n by omega, show s - 1 + 1 = s by omega] at hid; exact hid.symm
/-- First Vandermonde sum on permutation level-set indices. -/
theorem sum_choose_permLevelSet {k i j : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ k)
    (hj1 : 1 ≤ j) (hj : j ≤ k) :
    (∑ ℓ ∈ Finset.Icc 1 (min i j), (i - 1).choose (ℓ - 1) * (k - i).choose (j - ℓ)) =
      (k - 1).choose (j - 1) := by
  rw [sum_Icc_succ, Finset.sum_congr rfl (fun s _ ↦ show
      (i - 1).choose (s + 1 - 1) * (k - i).choose (j - (s + 1)) =
      (i - 1).choose s * (k - i).choose (j - 1 - s) by congr 2; omega),
    vandermonde_range_min (by omega) (by omega), show i - 1 + (k - i) = k - 1 by omega]
/-- Second Vandermonde sum on permutation level-set indices for `1 ≤ i ≤ k` and `2 ≤ j ≤ k`. -/
theorem sum_mul_choose_permLevelSet {k i j : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ k)
    (hj2 : 2 ≤ j) (hj : j ≤ k) :
    (∑ s ∈ Finset.Icc 1 (min i j - 1), s * (i - 1).choose s * (k - i).choose (j - s - 1)) =
      (i - 1) * (k - 2).choose (j - 2) := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2; · simp
  have hterm : ∀ s ∈ Finset.Icc 1 (min i j - 1),
      s * (i - 1).choose s * (k - i).choose (j - s - 1) =
        (i - 1) * ((i - 2).choose (s - 1) * (k - i).choose (j - s - 1)) := fun s hs ↦ by
    have hid := choose_mul_eq_mul_choose_pred (n := i - 1) (s := s) (by omega)
      (Finset.mem_Icc.mp hs).1; rw [show i - 1 - 1 = i - 2 by omega] at hid
    linear_combination (k - i).choose (j - s - 1) * hid
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_succ]; congr 1
  rw [Finset.sum_congr rfl (fun u _ ↦ show
      (i - 2).choose (u + 1 - 1) * (k - i).choose (j - (u + 1) - 1) =
      (i - 2).choose u * (k - i).choose (j - 2 - u) by congr 2; omega),
    vandermonde_range_min (by omega) (by omega), show i - 2 + (k - i) = k - 2 by omega]
private lemma sum_perm_fiberwise {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (g : ℕ → ℕ) :
    (∑ π : Equiv.Perm (Fin k),
      g (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card) =
      ∑ ℓ ∈ Finset.range (min i j + 1), (permLevelSet k i j ℓ).card * g ℓ := by
  have hmaps : ∀ π ∈ (univ : Finset (Equiv.Perm (Fin k))),
      (univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card ∈ range (min i j + 1) :=
    fun π _ ↦ mem_range.mpr (by
      have q := quadrant_cards_of_mem_permLevelSet hi hj (π := π) (mem_permLevelSet_iff.mpr rfl)
      omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_congr rfl (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]),
    Finset.sum_const, smul_eq_mul, permLevelSet_def]
private lemma sum_card_permLevelSet_mul {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    (∑ π : Equiv.Perm (Fin k),
      (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card) =
      i * j * (k - 1).factorial := by
  rcases eq_zero_or_pos i with rfl | hi1; · simp
  rcases eq_zero_or_pos j with rfl | hj1; · simp
  rw [sum_perm_fiberwise hi hj (fun x ↦ x),
    sum_range_succ_eq_Icc _ (fun ℓ ↦ (permLevelSet k i j ℓ).card * ℓ) (mul_zero _)]
  have hterm : ∀ ℓ ∈ Finset.Icc 1 (min i j), (permLevelSet k i j ℓ).card * ℓ =
      j.factorial * (k - j).factorial * i *
        ((i - 1).choose (ℓ - 1) * (k - i).choose (j - ℓ)) := fun ℓ hℓ ↦ by
    obtain ⟨hℓ1, hℓm⟩ := Finset.mem_Icc.mp hℓ
    rw [card_permLevelSet_eq_mul_choose hi hj (le_trans hℓm (min_le_right i j))]
    linear_combination j.factorial * (k - j).factorial * (k - i).choose (j - ℓ) *
      choose_mul_eq_mul_choose_pred hi1 hℓ1
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_permLevelSet hi1 hi hj1 hj,
    ← Nat.mul_factorial_pred hj1.ne',
    ← choose_mul_fac (n := k - 1) (r := j - 1) (m := k - j) (by omega) (by omega)]; ring
private lemma sum_card_permLevelSet_mul_sq {k i j : ℕ} (hk : 2 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    (∑ π : Equiv.Perm (Fin k),
      (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card ^ 2) =
      i * j * (k - 1).factorial + i * (i - 1) * j * (j - 1) * (k - 2).factorial := by
  have hdecomp : ∀ c : ℕ, c ^ 2 = c + c * (c - 1) := fun c ↦ by
    cases c with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
  simp_rw [hdecomp, Finset.sum_add_distrib, sum_card_permLevelSet_mul hi hj]
  congr 1; rw [sum_perm_fiberwise hi hj (fun ℓ ↦ ℓ * (ℓ - 1))]
  by_cases hij1 : i ≤ 1 ∨ j ≤ 1
  · refine (Finset.sum_eq_zero fun ℓ hℓ ↦ ?_).trans ?_
    · have hle : ℓ ≤ 1 := by have := Finset.mem_range.mp hℓ; omega
      interval_cases ℓ <;> simp
    · rcases hij1 with hi1 | hj1 <;> [interval_cases i; interval_cases j] <;> simp
  · push Not at hij1; obtain ⟨hi2, hj2⟩ := hij1
    rw [sum_range_succ_eq_Icc _ (fun ℓ ↦ (permLevelSet k i j ℓ).card * (ℓ * (ℓ - 1))) (by simp),
      sum_Icc_succ, ← Nat.sub_add_cancel (show 1 ≤ min i j by omega),
      sum_range_succ_eq_Icc _
        (fun s ↦ (permLevelSet k i j (s + 1)).card * ((s + 1) * (s + 1 - 1))) (by simp)]
    have hterm : ∀ s ∈ Finset.Icc 1 (min i j - 1),
        (permLevelSet k i j (s + 1)).card * ((s + 1) * (s + 1 - 1)) =
          j.factorial * (k - j).factorial * i *
            (s * (i - 1).choose s * (k - i).choose (j - s - 1)) := fun s hs ↦ by
      have hsm := (Finset.mem_Icc.mp hs).2
      have hid := choose_mul_eq_mul_choose_pred (n := i) (s := s + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hid
      rw [card_permLevelSet_eq_mul_choose hi hj (by omega), show s + 1 - 1 = s by omega,
        show j - (s + 1) = j - s - 1 by omega]
      linear_combination j.factorial * (k - j).factorial * s * (k - i).choose (j - s - 1) * hid
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_mul_choose_permLevelSet (by omega) hi hj2 hj,
      ← Nat.mul_factorial_pred (show j ≠ 0 by omega),
      ← Nat.mul_factorial_pred (show j - 1 ≠ 0 by omega), show j - 1 - 1 = j - 2 by omega,
      ← choose_mul_fac (n := k - 2) (r := j - 2) (m := k - j) (by omega) (by omega)]; ring
/-- Index-level expected value: `\mathbb{E}[X_k(i / k, j / k)] = (i / k) * (j / k)`. -/
theorem expected_randomPermCopula_copulaGridPoint {k : ℕ} [NeZero k] (i j : Fin (k + 1)) :
    ∫ C, randomPermCopula k (copulaGridPoint k i) (copulaGridPoint k j) C ∂permCopulaMeasure k =
      (copulaGridPoint k i : ℝ) * copulaGridPoint k j := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hk1 : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [integral_permCopulaMeasure, ← Nat.mul_factorial_pred (NeZero.ne k)]
  simp only [randomPermCopula_copulaGridPoint, discreteCopulaPerm_apply, div_eq_mul_inv,
    ← Finset.sum_mul, ← Nat.cast_sum,
    sum_card_permLevelSet_mul (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt),
    coe_copulaGridPoint]; push_cast; field_simp [hk, hk1]
/-- **Expected value of `X_k(u, v)`**: `\mathbb{E}[X_k(u, v)] = u v` on `\Delta_k`. -/
theorem expected_randomPermCopula {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) :
    ∫ C, randomPermCopula k u v C ∂permCopulaMeasure k = (u : ℝ) * v := by
  rcases (mem_discreteGrid_iff k).mp hu with ⟨i, rfl⟩
  rcases (mem_discreteGrid_iff k).mp hv with ⟨j, rfl⟩
  exact expected_randomPermCopula_copulaGridPoint i j
/-- **Second moment of `X_k(i / k, j / k)`** for `2 ≤ k`. -/
theorem secondMoment_randomPermCopula {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin (k + 1)) :
    ∫ C, (randomPermCopula k (copulaGridPoint k i) (copulaGridPoint k j) C) ^ 2
        ∂permCopulaMeasure k = (i : ℝ) * j / (k : ℝ) ^ 3 +
      (i : ℝ) * ((i : ℝ) - 1) * j * ((j : ℝ) - 1) / ((k : ℝ) ^ 3 * ((k : ℝ) - 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k ≠ 1 by omega))
  have hk2 : ((k - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc (n : ℕ) : (n : ℝ) * ((n - 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by cases n <;> simp
  have hc' (x : ℝ) (n : ℕ) : x * (n : ℝ) * ((n - 1 : ℕ) : ℝ) = x * (n : ℝ) * ((n : ℝ) - 1) := by
    rw [mul_assoc, hc, ← mul_assoc]
  have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : (k - 1) * (k - 2).factorial = (k - 1).factorial := by
    simpa [show k - 1 - 1 = k - 2 by omega] using Nat.mul_factorial_pred (n := k - 1) (by omega)
  have hsum : (∑ π : Equiv.Perm (Fin k),
      (randomPermCopula k (copulaGridPoint k i) (copulaGridPoint k j)
        (discreteCopulaPerm k π)) ^ 2) = (((∑ π : Equiv.Perm (Fin k),
        (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card ^ 2) : ℕ) : ℝ) /
        (k : ℝ) ^ 2 := by
    simp only [randomPermCopula_copulaGridPoint, discreteCopulaPerm_apply, div_pow]
    simp_rw [← Nat.cast_pow]; rw [← Finset.sum_div, ← Nat.cast_sum]
  rw [integral_permCopulaMeasure, hsum,
    sum_card_permLevelSet_mul_sq hk (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt),
    ← Nat.mul_factorial_pred (NeZero.ne k), ← h2]
  simp only [Nat.cast_add, Nat.cast_mul, hksub, hc, hc']; field_simp [hk0, hk1, hk2]
/-- Index-level variance of `X_k(i / k, j / k)` for `2 ≤ k`. -/
theorem variance_randomPermCopula_copulaGridPoint {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (i j : Fin (k + 1)) :
    variance (randomPermCopula k (copulaGridPoint k i) (copulaGridPoint k j))
        (permCopulaMeasure k) = (copulaGridPoint k i : ℝ) * copulaGridPoint k j *
        (1 - copulaGridPoint k i) * (1 - copulaGridPoint k j) / ((k : ℝ) - 1) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k ≠ 1 by omega))
  rw [variance_eq_sub (memLp_permCopulaMeasure _)]
  simp only [Pi.pow_apply, secondMoment_randomPermCopula hk i j,
    expected_randomPermCopula_copulaGridPoint i j, coe_copulaGridPoint]
  field_simp [hk0, hk1]; ring
/-- **Variance of `X_k(u, v)`**: `\mathbb{V}[X_k(u, v)] = u v (1 - u) (1 - v) / (k - 1)`. -/
theorem variance_randomPermCopula {k : ℕ} [NeZero k] (hk : 2 ≤ k) {u v : unitInterval}
    (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) :
    variance (randomPermCopula k u v) (permCopulaMeasure k) =
      (u : ℝ) * v * (1 - u) * (1 - v) / ((k : ℝ) - 1) := by
  rcases (mem_discreteGrid_iff k).mp hu with ⟨i, rfl⟩
  rcases (mem_discreteGrid_iff k).mp hv with ⟨j, rfl⟩
  exact variance_randomPermCopula_copulaGridPoint hk i j

/-! ### 5. Rectangle Level Sets `L_{R,t}` and Shift Invariance of Volume Distributions -/

/-- On `[0, u] × [0, v]`, `\mathbb{P}[\mathrm{V}_{X_k}(R) = t] = \mathbb{P}[X_k(u, v) = t]`. -/
theorem prob_meshRectVol_zero_left_eq {k : ℕ} [NeZero k] (u v t : unitInterval) :
    (permCopulaMeasure k).real {C | C.meshRectVol 0 u 0 v = (t : ℝ)} =
      (permCopulaMeasure k).real {C | randomPermCopula k u v C = (t : ℝ)} := by
  simp [randomPermCopula_apply]
/-- Rectangle level set `L_{R,t}` of permutations `π` with `(C_π).rectVol i₁ i₂ j₁ j₂ = ℓ / k`. -/
def permRectLevelSet (k : ℕ) [NeZero k] (i₁ i₂ j₁ j₂ ℓ : Fin (k + 1)) :
    Finset (Equiv.Perm (Fin k)) :=
  @Finset.filter _ (fun π ↦ (discreteCopulaPerm k π).rectVol i₁ i₂ j₁ j₂ =
    (copulaGridPoint k ℓ : ℝ)) (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `permRectLevelSet`. -/
theorem permRectLevelSet_def (k : ℕ) [NeZero k] (i₁ i₂ j₁ j₂ ℓ : Fin (k + 1)) :
    permRectLevelSet k i₁ i₂ j₁ j₂ ℓ = @Finset.filter _ (fun π ↦
      (discreteCopulaPerm k π).rectVol i₁ i₂ j₁ j₂ = (copulaGridPoint k ℓ : ℝ))
      (Classical.decPred _) Finset.univ := (rfl)
/-- Membership characterization for `permRectLevelSet`. -/
@[simp] theorem mem_permRectLevelSet_iff {k : ℕ} [NeZero k] {i₁ i₂ j₁ j₂ ℓ : Fin (k + 1)}
    {π : Equiv.Perm (Fin k)} : π ∈ permRectLevelSet k i₁ i₂ j₁ j₂ ℓ ↔
      (discreteCopulaPerm k π).rectVol i₁ i₂ j₁ j₂ = (copulaGridPoint k ℓ : ℝ) := by
  simp [permRectLevelSet_def]
/-- Discrete rectangle volume of `discreteCopulaPerm k π` on `[i₁, i₂] × [j₁, j₂]`. -/
theorem rectVol_discreteCopulaPerm {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k))
    {i₁ i₂ j₁ j₂ : Fin (k + 1)} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    (discreteCopulaPerm k π).rectVol i₁ i₂ j₁ j₂ =
      ((Finset.univ.filter fun a : Fin k ↦ (i₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i₂ : ℕ) ∧
        (j₁ : ℕ) ≤ (π a : ℕ) ∧ (π a : ℕ) < (j₂ : ℕ)).card : ℝ) / k := by
  rw [(discreteCopulaPerm k π).rectVol_eq_sum_weightMatrix hi hj, weightMatrix_discreteCopulaPerm]
  have hinner (a : Fin k) : (∑ b : Fin k, if (i₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i₂ : ℕ) ∧
      (j₁ : ℕ) ≤ (b : ℕ) ∧ (b : ℕ) < (j₂ : ℕ) then permWeightMatrix π a b else 0) =
      if (i₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i₂ : ℕ) ∧
        (j₁ : ℕ) ≤ (π a : ℕ) ∧ (π a : ℕ) < (j₂ : ℕ) then (k : ℝ)⁻¹ else 0 := by
    rw [Finset.sum_eq_single (π a) (fun _ _ hb ↦ by simp [permWeightMatrix_apply, hb.symm])
      (by simp)]; simp [permWeightMatrix_apply]
  simp_rw [hinner]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
/-- Combinatorial characterization of `permRectLevelSet` for `i₁ ≤ i₂` and `j₁ ≤ j₂`. -/
theorem mem_permRectLevelSet_iff_card {k : ℕ} [NeZero k] {i₁ i₂ j₁ j₂ : Fin (k + 1)}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (ℓ : Fin (k + 1)) (π : Equiv.Perm (Fin k)) :
    π ∈ permRectLevelSet k i₁ i₂ j₁ j₂ ℓ ↔
      (Finset.univ.filter fun a : Fin k ↦ (i₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i₂ : ℕ) ∧
        (j₁ : ℕ) ≤ (π a : ℕ) ∧ (π a : ℕ) < (j₂ : ℕ)).card = (ℓ : ℕ) := by
  rw [mem_permRectLevelSet_iff, rectVol_discreteCopulaPerm π hi hj, coe_copulaGridPoint,
    div_left_inj₀ (Nat.cast_ne_zero.mpr (NeZero.ne k)), Nat.cast_inj]
/-- Four-subset cardinalities for any `π ∈ permRectLevelSet k i₁ i₂ j₁ j₂ ℓ`. -/
theorem quadrant_cards_of_mem_permRectLevelSet {k : ℕ} [NeZero k] {i₁ i₂ j₁ j₂ ℓ : Fin (k + 1)}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) {π : Equiv.Perm (Fin k)}
    (hπ : π ∈ permRectLevelSet k i₁ i₂ j₁ j₂ ℓ) :
    let I := Finset.univ.filter fun a : Fin k ↦ (i₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i₂ : ℕ)
    let J := Finset.univ.filter fun b : Fin k ↦ (j₁ : ℕ) ≤ (b : ℕ) ∧ (b : ℕ) < (j₂ : ℕ)
    (I.filter fun a ↦ π a ∈ J).card = (ℓ : ℕ) ∧
      (I.filter fun a ↦ π a ∉ J).card = ((i₂ : ℕ) - i₁) - ℓ ∧
      ((Finset.univ \ I).filter fun a ↦ π a ∈ J).card = ((j₂ : ℕ) - j₁) - ℓ ∧
      ((Finset.univ \ I).filter fun a ↦ π a ∉ J).card =
        k + ℓ - ((i₂ : ℕ) - i₁) - ((j₂ : ℕ) - j₁) := by
  intro I J; have h1 : (I.filter fun a ↦ π a ∈ J).card = (ℓ : ℕ) := by
    convert (mem_permRectLevelSet_iff_card hi hj ℓ π).mp hπ using 2; ext a; simp [I, J, and_assoc]
  have q := block_quadrant_cards I J π h1
  rw [card_filter_ico_fin i₁ i₂, card_filter_ico_fin j₁ j₂] at q
  exact ⟨h1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2⟩
/-- **Cardinality shift-invariance of `L_{R,t}`**: `#L_{R,t} = #L_{i₂ - i₁, j₂ - j₁, ℓ}`. -/
theorem card_permRectLevelSet_eq {k : ℕ} [NeZero k] {i₁ i₂ j₁ j₂ : Fin (k + 1)}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (ℓ : Fin (k + 1)) :
    (permRectLevelSet k i₁ i₂ j₁ j₂ ℓ).card =
      (permLevelSet k ((i₂ : ℕ) - i₁) ((j₂ : ℕ) - j₁) ℓ).card := by
  let I := univ.filter fun a : Fin k ↦ (i₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i₂ : ℕ)
  let J := univ.filter fun b : Fin k ↦ (j₁ : ℕ) ≤ (b : ℕ) ∧ (b : ℕ) < (j₂ : ℕ)
  have heq : permRectLevelSet k i₁ i₂ j₁ j₂ ℓ = univ.filter fun π : Equiv.Perm (Fin k) ↦
      (I.filter fun a ↦ π a ∈ J).card = (ℓ : ℕ) := by
    ext π; simp only [mem_permRectLevelSet_iff_card hi hj, mem_filter, mem_univ, true_and]
    rw [show (univ.filter fun a : Fin k ↦ (i₁ : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i₂ : ℕ) ∧
      (j₁ : ℕ) ≤ (π a : ℕ) ∧ (π a : ℕ) < (j₂ : ℕ)) = I.filter (π · ∈ J) by
        ext a; simp [I, J, and_assoc]]
  rw [heq, card_filter_perm_block I J, card_filter_ico_fin i₁ i₂, card_filter_ico_fin j₁ j₂,
    card_permLevelSet_of_bounds (by have := i₂.isLt; omega) (by have := j₂.isLt; omega)]
/-- Grid difference: `x, x₂ ∈ discreteGrid k` and `(x₂ : ℝ) = x + u` give `u ∈ discreteGrid k`. -/
theorem mem_discreteGrid_of_add_eq {k : ℕ} [NeZero k] {x u x₂ : unitInterval}
    (hx : x ∈ discreteGrid k) (hx₂ : x₂ ∈ discreteGrid k) (hxu : (x₂ : ℝ) = x + u) :
    u ∈ discreteGrid k ∧ gridVertexIndex k x ≤ gridVertexIndex k x₂ ∧
      (gridVertexIndex k u : ℕ) = (gridVertexIndex k x₂ : ℕ) - (gridVertexIndex k x : ℕ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hkx := mul_coe_eq_gridVertexIndex hx; have hkx₂ := mul_coe_eq_gridVertexIndex hx₂
  have hxle : (gridVertexIndex k x : ℕ) ≤ (gridVertexIndex k x₂ : ℕ) :=
    (Nat.cast_le (α := ℝ)).mp (by nlinarith [unitInterval.nonneg u, mul_add (k : ℝ) x u])
  let idx : Fin (k + 1) := ⟨(gridVertexIndex k x₂ : ℕ) - (gridVertexIndex k x : ℕ),
    lt_of_le_of_lt (Nat.sub_le _ _) (gridVertexIndex k x₂).isLt⟩
  have hu_eq : copulaGridPoint k idx = u := by
    ext; rw [coe_copulaGridPoint]; field_simp [hk_pos.ne']
    linarith [Nat.cast_sub (R := ℝ) hxle,
      show (k : ℝ) * x₂ = (k : ℝ) * x + (k : ℝ) * u by rw [hxu, mul_add]]
  exact ⟨(mem_discreteGrid_iff k).mpr ⟨idx, hu_eq⟩, hxle,
    by rw [← hu_eq, gridVertexIndex_copulaGridPoint]⟩
/-- **Shift invariance of rectangle volume laws**: on `x, y, x₂, y₂, t ∈ \delta_k` with
`x₂ = x + u, y₂ = y + v`: `\mathbb{P}[\mathrm{V}_{X_k}(R) = t] = \mathbb{P}[X_k(u, v) = t]`. -/
theorem prob_meshRectVol_randomPermCopula_eq {k : ℕ} [NeZero k]
    {x y u v x₂ y₂ t : unitInterval} (hx : x ∈ discreteGrid k) (hy : y ∈ discreteGrid k)
    (hx₂ : x₂ ∈ discreteGrid k) (hy₂ : y₂ ∈ discreteGrid k) (ht : t ∈ discreteGrid k)
    (hxu : (x₂ : ℝ) = x + u) (hyv : (y₂ : ℝ) = y + v) :
    (permCopulaMeasure k).real {C | C.meshRectVol x x₂ y y₂ = (t : ℝ)} =
      (permCopulaMeasure k).real {C | randomPermCopula k u v C = (t : ℝ)} := by
  classical obtain ⟨-, hxle, hidx_u⟩ := mem_discreteGrid_of_add_eq hx hx₂ hxu
  obtain ⟨-, hyle, hidx_v⟩ := mem_discreteGrid_of_add_eq hy hy₂ hyv
  rw [permCopulaMeasure_real_setOf, prob_randomPermCopula_eq_card_permLevelSet ht]
  have hset : (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦
      (discreteCopulaPerm k π).meshRectVol x x₂ y y₂ = (t : ℝ)) =
      permRectLevelSet k (gridVertexIndex k x) (gridVertexIndex k x₂)
        (gridVertexIndex k y) (gridVertexIndex k y₂) (gridVertexIndex k t) := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_permRectLevelSet_iff]
    rw [DiscreteCopula.meshRectVol_eq_rectVol, copulaGridPoint_gridVertexIndex ht]
  rw [hset, card_permRectLevelSet_eq hxle hyle (gridVertexIndex k t), hidx_u, hidx_v]

end Papers.arxiv_2603_13953
