module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Universality results for
   random matrices over finite local rings", arXiv:2601.10821 (v2),
   https://arxiv.org/abs/2601.10821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10821.Equidistribution
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.CharP.LocalRing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# $\mathcal{C}_3$ Bounds, Index Discarding, and Combinatorial Estimate

Formalizes `Main_File.tex` §3.5 (lines 1974–2484): uniform Fourier gap (`exists_fourier_gap_nat`),
iterative index-discarding (`exists_index_subset_c3`), quotient $\ell^\infty$ bounds
(`lem:betaepsilon`), auxiliary $\mathcal{C}_3$ theorem (`thm:auxcthree`), combinatorial estimates
(`eqn:combinatorialbound`, repaired `eqn:combinatorialboundtwo`, plus
`counterexample_combinatorialboundtwo_submodule`), and `thm:maincthreetheorem`
(`sum_tupleClassC3_pmfLinfNorm_pow_le`).

## Formalization notes

See `Papers/arxiv_2601_10821/README.md` for `eqn:combinatorialboundtwo` (lines 2413–2423), where
the stronger bound holds when $\pi$ is *not* an $R$-submodule (refuted when $\pi$ is an
$R$-submodule by `counterexample_combinatorialboundtwo_submodule`).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2601_10821

section SubLinCombAndFourierGap

private lemma pmf_map_const_eq_pure {X Y : Type*} (p : PMF X) (y : Y) :
    p.map (fun _ ↦ y) = PMF.pure y := by
  classical
  ext z; rw [PMF.map_apply, PMF.pure_apply]; by_cases h : z = y <;> simp [h]
private lemma addConv_pure_zero_right {G : Type*} [AddCommMonoid G] (p : PMF G) :
    p.addConv (PMF.pure 0) = p := by
  rw [PMF.addConv_pure_right]; convert p.map_id using 2; ext x; exact add_zero x
private lemma addConv_pure_zero_left {G : Type*} [AddCommMonoid G] (p : PMF G) :
    (PMF.pure 0).addConv p = p := by
  rw [PMF.addConv_comm, addConv_pure_zero_right]
private lemma addConv_assoc {G : Type*} [AddCommMonoid G] (p q r : PMF G) :
    (p.addConv q).addConv r = p.addConv (q.addConv r) := by
  classical
  have hprod : ((p.prod q).prod r).map (Equiv.prodAssoc G G G) = p.prod (q.prod r) := by
    ext ⟨x, y, z⟩
    rw [PMF.map_apply, tsum_eq_single ((x, y), z)]
    · simp [PMF.prod_apply, mul_assoc]
    · intro ⟨⟨a, b⟩, c⟩ hu; split_ifs with h <;> [exact (hu (by cases h; rfl)).elim; rfl]
  conv_lhs => rw [PMF.addConv_def, PMF.addConv_def, ← r.map_id, ← PMF.prod_map, PMF.map_comp]
  conv_rhs => rw [PMF.addConv_def, PMF.addConv_def, ← p.map_id, ← PMF.prod_map, PMF.map_comp]
  rw [← hprod, PMF.map_comp]
  congr 1; funext ⟨⟨x, y⟩, z⟩; exact add_assoc x y z
private lemma pmfFourierCoeff_map {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite G] [Finite H] (f : G →+ H) (ζ : PMF G) (ψ : AddChar H ℂ) :
    pmfFourierCoeff (ζ.map f) ψ = pmfFourierCoeff ζ (ψ.compAddMonoidHom f) := by
  classical
  cases nonempty_fintype G; cases nonempty_fintype H
  rw [pmfFourierCoeff_eq_sum, pmfFourierCoeff_eq_sum, toProbDist_map]
  simp_rw [signedPushforward_apply, tsum_fintype, Complex.ofReal_sum, Finset.sum_mul]
  have h1 : ∀ y : H, ∑ x : {x : G // f x = y}, (ζ.toProbDist x.1 : ℂ) * ψ y =
      ∑ x : {x : G // f x = y}, (ζ.toProbDist x.1 : ℂ) * ψ (f x.1) :=
    fun y ↦ Finset.sum_congr rfl fun x _ ↦ by rw [x.2]
  simp_rw [h1]
  rw [← Fintype.sum_sigma (f := fun p : (Σ y : H, {x : G // f x = y}) ↦
    (ζ.toProbDist p.2.1 : ℂ) * ψ (f p.2.1))]
  exact (Equiv.sigmaFiberEquiv f).sum_comp fun x : G ↦ (ζ.toProbDist x : ℂ) * ψ (f x)

/-- Distribution of the partial random linear combination $\sum_{i \in s} \xi_i m_i$ obtained by
zeroing out coordinates outside `s : Finset (Fin n)`. -/
noncomputable def pmfSubLinComb {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (m : Fin n → M) (μ : PMF R) (s : Finset (Fin n)) : PMF M :=
  pmfLinComb (fun i : Fin n ↦ if i ∈ s then m i else 0) μ
lemma pmfSubLinComb_def {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (m : Fin n → M) (μ : PMF R) (s : Finset (Fin n)) :
    pmfSubLinComb m μ s = pmfLinComb (fun i : Fin n ↦ if i ∈ s then m i else 0) μ := rfl
@[simp] lemma pmfSubLinComb_univ {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (m : Fin n → M) (μ : PMF R) : pmfSubLinComb m μ Finset.univ = pmfLinComb m μ := by
  simp [pmfSubLinComb_def]
@[simp] lemma pmfSubLinComb_empty {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (m : Fin n → M) (μ : PMF R) : pmfSubLinComb m μ ∅ = PMF.pure 0 := by
  simp [pmfSubLinComb_def, pmfLinComb_def, pmf_map_const_eq_pure]
lemma pmfSubLinComb_union_of_disjoint {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (m : Fin n → M) (μ : PMF R) {s t : Finset (Fin n)} (h : Disjoint s t) :
    pmfSubLinComb m μ (s ∪ t) = (pmfSubLinComb m μ s).addConv (pmfSubLinComb m μ t) := by
  induction n with
  | zero => simp [pmfSubLinComb_def, addConv_pure_zero_left]
  | succ n ih =>
    let flt (u : Finset (Fin (n + 1))) := Finset.univ.filter fun i : Fin n ↦ i.succ ∈ u
    have hdisj' : Disjoint (flt s) (flt t) := Finset.disjoint_left.mpr fun i his hit ↦
      Finset.disjoint_left.mp h (Finset.mem_filter.mp his).2 (Finset.mem_filter.mp hit).2
    have hst' : flt s ∪ flt t = flt (s ∪ t) := by ext i; simp [flt]
    have htail (u : Finset (Fin (n + 1))) :
        Fin.tail (fun i : Fin (n + 1) ↦ if i ∈ u then m i else 0) =
          fun i : Fin n ↦ if i ∈ flt u then Fin.tail m i else 0 := by ext i; simp [Fin.tail, flt]
    rw [pmfSubLinComb_def, pmfSubLinComb_def, pmfSubLinComb_def, pmfLinComb_succ, pmfLinComb_succ,
      pmfLinComb_succ, htail, htail, htail, ← hst']
    have ih' := ih (Fin.tail m) hdisj'; simp only [pmfSubLinComb_def] at ih'; rw [ih']
    by_cases h0s : (0 : Fin (n + 1)) ∈ s <;> by_cases h0t : (0 : Fin (n + 1)) ∈ t
    · exact (Finset.disjoint_left.mp h h0s h0t).elim
    · simp only [h0s, h0t, Finset.mem_union_left t h0s, ↓reduceIte, smul_zero,
        pmf_map_const_eq_pure, addConv_pure_zero_left, addConv_assoc]
    · simp only [h0s, h0t, Finset.mem_union_right s h0t, ↓reduceIte, smul_zero,
        pmf_map_const_eq_pure, addConv_pure_zero_left]
      rw [← addConv_assoc, PMF.addConv_comm (μ.map (· • m 0)), addConv_assoc]
    · simp [h0s, h0t, pmf_map_const_eq_pure, addConv_pure_zero_left]
lemma pmfSubLinComb_singleton {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (m : Fin n → M) (μ : PMF R) (i₀ : Fin n) :
    pmfSubLinComb m μ {i₀} = μ.map (· • m i₀) := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    rw [pmfSubLinComb_def, pmfLinComb_succ]; refine Fin.cases ?_ (fun j ↦ ?_) i₀
    · have htail : Fin.tail (fun i : Fin (n + 1) ↦ if i ∈ ({0} : Finset _) then m i else 0) =
          fun _ : Fin n ↦ (0 : M) := by ext i; simp [Fin.tail, Fin.succ_ne_zero]
      rw [htail, show pmfLinComb (fun _ : Fin n ↦ (0 : M)) μ = PMF.pure 0 by
        simp [pmfLinComb_def, pmf_map_const_eq_pure]]; simp [addConv_pure_zero_right]
    · have h0 : (0 : Fin (n + 1)) ∉ ({j.succ} : Finset _) := by simp [Ne.symm (Fin.succ_ne_zero j)]
      have htail : Fin.tail (fun i : Fin (n + 1) ↦ if i ∈ ({j.succ} : Finset _) then m i else 0) =
          fun i : Fin n ↦ if i ∈ ({j} : Finset _) then Fin.tail m i else 0 := by
        ext i; simp [Fin.tail]
      rw [htail]; simp only [h0, ↓reduceIte, smul_zero, pmf_map_const_eq_pure,
        addConv_pure_zero_left]; exact ih (Fin.tail m) j
lemma pmfFourierCoeff_pmfSubLinComb {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [Finite M] {n : ℕ} (m : Fin n → M) (μ : PMF R) (s : Finset (Fin n)) (ψ : AddChar M ℂ) :
    pmfFourierCoeff (pmfSubLinComb m μ s) ψ = ∏ i ∈ s, pmfFourierCoeff (μ.map (· • m i)) ψ := by
  rw [pmfSubLinComb_def, pmfFourierCoeff_pmfLinComb]
  have h1 : ∀ i : Fin n, pmfFourierCoeff (μ.map (· • (if i ∈ s then m i else 0))) ψ =
      if i ∈ s then pmfFourierCoeff (μ.map (· • m i)) ψ else 1 := fun i ↦ by
    by_cases hi : i ∈ s
    · simp [hi]
    · simp only [hi, ↓reduceIte, smul_zero, pmf_map_const_eq_pure, pmfFourierCoeff_eq_one_iff,
        PMF.support_pure, Set.mem_singleton_iff]; rintro g rfl; exact ψ.map_zero_eq_one
  simp_rw [h1, Finset.prod_ite_mem, Finset.univ_inter]
lemma support_pmfSubLinComb_subset_addSubgroup_iff {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] {n : ℕ} (m : Fin n → M) {μ : PMF R} (h0 : (0 : R) ∈ μ.support)
    (s : Finset (Fin n)) (H : AddSubgroup M) :
    (pmfSubLinComb m μ s).support ⊆ (H : Set M) ↔ ∀ i ∈ s, ∀ r ∈ μ.support, r • m i ∈ H := by
  rw [pmfSubLinComb_def, support_pmfLinComb_subset_addSubgroup_iff _ h0]
  refine ⟨fun h i hi r hr ↦ by simpa [hi] using h i r hr, fun h i r hr ↦ ?_⟩
  by_cases hi : i ∈ s <;> [simpa only [hi, ↓reduceIte] using h i hi r hr; simp [hi, H.zero_mem]]

/-- **Uniform Fourier gap exponent** (`Main_File.tex` §3.5, lines 2004–2020):
for finite `R`, finite `R`-module `M`, `ε > 0`, and `ν : PMF (R ⧸ Module.annihilator R M)` with
`0 ∈ ν.support`, there exists `T > 0` (depending only on `ε`, `M`, and `ν`) such that for every
`μ : PMF R` pushing forward to `ν`, every `m : M`, and every `ψ : AddChar M ℂ`, either
`pmfFourierCoeff (μ.map (· • m)) ψ = 1` or
`‖pmfFourierCoeff (μ.map (· • m)) ψ‖ < (ε / Nat.card M) ^ (T⁻¹ : ℝ)`. -/
theorem exists_fourier_gap_nat {R M : Type*} [CommRing R] [Finite R] [AddCommGroup M]
    [Module R M] [Finite M] {ε : ℝ} (hε : 0 < ε) (ν : PMF (R ⧸ Module.annihilator R M))
    (h0ν : (0 : R ⧸ Module.annihilator R M) ∈ ν.support) :
    ∃ T : ℕ, 0 < T ∧
      ∀ (μ : PMF R), μ.map (Ideal.Quotient.mk (Module.annihilator R M)) = ν →
        ∀ (m : M) (ψ : AddChar M ℂ),
          pmfFourierCoeff (μ.map (· • m)) ψ = 1 ∨
            ‖pmfFourierCoeff (μ.map (· • m)) ψ‖ < (ε / (Nat.card M : ℝ)) ^ ((T : ℝ)⁻¹) := by
  classical
  let Q := R ⧸ Module.annihilator R M
  have _ : Finite Q := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  cases nonempty_fintype Q
  let vals : Finset ℝ :=
    (Finset.univ.filter fun φ : AddChar Q ℂ ↦ ‖pmfFourierCoeff ν φ‖ < 1).image
      fun φ ↦ ‖pmfFourierCoeff ν φ‖
  have hfactor : ∀ (μ : PMF R), μ.map (Ideal.Quotient.mk (Module.annihilator R M)) = ν →
      ∀ (m : M) (ψ : AddChar M ℂ), ∃ φ : AddChar Q ℂ,
      pmfFourierCoeff (μ.map (· • m)) ψ = pmfFourierCoeff ν φ := fun μ hμ m ψ ↦ by
    let l : Q →+ M := QuotientAddGroup.lift (Module.annihilator R M).toAddSubgroup
      { toFun := (· • m), map_zero' := zero_smul R m, map_add' := fun a b ↦ add_smul a b m }
      fun r hr ↦ (Module.mem_annihilator.mp hr) m
    refine ⟨ψ.compAddMonoidHom l, ?_⟩
    rw [show μ.map (· • m) = ν.map l by
      rw [show (· • m) = (l : Q → M) ∘ (Ideal.Quotient.mk (Module.annihilator R M)) from rfl,
        ← PMF.map_comp, hμ], pmfFourierCoeff_map]
  by_cases hne : vals.Nonempty
  · let c : ℝ := vals.max' hne
    obtain ⟨φ₀, hφ₀, hφ₀eq⟩ := Finset.mem_image.mp (Finset.max'_mem vals hne)
    have hc_lt : c < 1 := by
      change vals.max' hne < 1; rw [← hφ₀eq]; exact (Finset.mem_filter.mp hφ₀).2
    have hc_nn : 0 ≤ c := by change 0 ≤ vals.max' hne; rw [← hφ₀eq]; exact norm_nonneg _
    obtain ⟨T₀, hT₀⟩ :=
      exists_pow_lt_of_lt_one (div_pos hε (Nat.cast_pos.mpr (Nat.card_pos (α := M)))) hc_lt
    refine ⟨T₀ + 1, Nat.succ_pos T₀, fun μ hμ m ψ ↦ ?_⟩
    obtain ⟨φ, hφeq⟩ := hfactor μ hμ m ψ; rw [hφeq]
    by_cases h1 : pmfFourierCoeff ν φ = 1
    · exact Or.inl h1
    · right
      have hlt1 : ‖pmfFourierCoeff ν φ‖ < 1 := lt_of_le_of_ne (norm_pmfFourierCoeff_le_one ν φ)
        fun hnorm ↦ h1 ((norm_pmfFourierCoeff_eq_one_iff h0ν φ).mp hnorm)
      have hle_c : ‖pmfFourierCoeff ν φ‖ ≤ c := Finset.le_max' vals _
        (Finset.mem_image.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1⟩, rfl⟩)
      have hpow : ‖pmfFourierCoeff ν φ‖ ^ (T₀ + 1) < ε / (Nat.card M : ℝ) :=
        ((pow_le_pow_left₀ (norm_nonneg _) hle_c _).trans_eq (pow_succ c T₀)).trans_lt
          ((mul_le_mul_of_nonneg_left hc_lt.le (pow_nonneg hc_nn _)).trans_lt (by rwa [mul_one]))
      have hTpos : (0 : ℝ) < ((T₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T₀)
      calc ‖pmfFourierCoeff ν φ‖
          = (‖pmfFourierCoeff ν φ‖ ^ (T₀ + 1)) ^ ((T₀ + 1 : ℕ) : ℝ)⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
              mul_inv_cancel₀ hTpos.ne', Real.rpow_one]
        _ < (ε / (Nat.card M : ℝ)) ^ ((T₀ + 1 : ℕ) : ℝ)⁻¹ :=
            Real.rpow_lt_rpow (pow_nonneg (norm_nonneg _) _) hpow (inv_pos.mpr hTpos)
  · refine ⟨1, one_pos, fun μ hμ m ψ ↦ Or.inl ?_⟩
    obtain ⟨φ, hφeq⟩ := hfactor μ hμ m ψ; rw [hφeq]; by_contra hne1
    exact hne ⟨‖pmfFourierCoeff ν φ‖, Finset.mem_image.mpr ⟨φ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_le_of_ne (norm_pmfFourierCoeff_le_one ν φ)
        fun hnorm ↦ hne1 ((norm_pmfFourierCoeff_eq_one_iff h0ν φ).mp hnorm)⟩, rfl⟩⟩

end SubLinCombAndFourierGap

section IndexDiscardingAndAuxC3

/-- Number of coordinates `i : Fin n` for which `μ.support • m i` is not contained in `π`. -/
noncomputable def badSupportCount {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {n : ℕ} (m : Fin n → M) (μ : PMF R) (π : AddSubgroup M) : ℕ :=
  Nat.card {i : Fin n // ¬ ∀ s ∈ μ.support, s • m i ∈ π}

lemma badSupportCount_def {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {n : ℕ} (m : Fin n → M) (μ : PMF R) (π : AddSubgroup M) :
    badSupportCount m μ π = Nat.card {i : Fin n // ¬ ∀ s ∈ μ.support, s • m i ∈ π} := rfl
lemma badSupportCount_eq_card_filter {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {n : ℕ} (m : Fin n → M) (μ : PMF R) (π : AddSubgroup M)
    [DecidablePred fun i : Fin n ↦ ¬ ∀ s ∈ μ.support, s • m i ∈ π] :
    badSupportCount m μ π =
      (Finset.univ.filter fun i : Fin n ↦ ¬ ∀ s ∈ μ.support, s • m i ∈ π).card := by
  rw [badSupportCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma pmf_map_toProbDist_le_of_fiber {X Y Z : Type*} (μ : PMF X) {f : X → Y} {g : X → Z}
    {y : Y} {z : Z} (h : ∀ x, f x = y → g x = z) :
    (μ.map f).toProbDist y ≤ (μ.map g).toProbDist z := by
  classical
  rw [PMF.toProbDist_apply, PMF.toProbDist_apply]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_; rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun x ↦ ?_; split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 (h x h1.symm).symm).elim
  · exact zero_le
  · exact le_rfl

private lemma isEpsEquidistributedOnSubgroup_of_dichotomy {R M : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [Finite M] {μ : PMF R} {ε : ℝ} (hε : 0 ≤ ε)
    {n : ℕ} {m : Fin n → M} {s : Finset (Fin n)}
    (hdich : ∀ ψ : AddChar M ℂ, pmfFourierCoeff (pmfSubLinComb m μ s) ψ = 1 ∨
      ‖pmfFourierCoeff (pmfSubLinComb m μ s) ψ‖ ≤ ε / (Nat.card M : ℝ)) :
    IsEpsEquidistributedOnSubgroup ε
      (AddSubgroup.closure (pmfSubLinComb m μ s).support) (pmfSubLinComb m μ s) := by
  let π := AddSubgroup.closure (pmfSubLinComb m μ s).support
  have hsupp : (pmfSubLinComb m μ s).support ⊆ (π : Set M) := AddSubgroup.subset_closure
  refine ⟨hsupp, fun ψ₀ hψ₀ ↦ ?_⟩; obtain ⟨ψ, hψ_ext⟩ := exists_addChar_extension π ψ₀
  have hcoeff_eq : (∑' h : π, ((pmfSubLinComb m μ s).toProbDist h.1 : ℂ) * ψ₀ h) =
      pmfFourierCoeff (pmfSubLinComb m μ s) ψ := by
    rw [pmfFourierCoeff_def, ← (Subtype.val_injective (p := (· ∈ π))).tsum_eq
      (f := fun x : M ↦ ((pmfSubLinComb m μ s).toProbDist x : ℂ) * ψ x)]
    · exact tsum_congr fun h ↦ by rw [hψ_ext h]
    · intro x hx; by_contra hne
      have hnz : (pmfSubLinComb m μ s).toProbDist x ≠ 0 := fun h ↦
        hx (show ((pmfSubLinComb m μ s).toProbDist x : ℂ) * ψ x = 0 by rw [h]; simp)
      exact hne ⟨⟨x, hsupp ((PMF.mem_support_iff _ _).mpr
        fun hz ↦ hnz (by simp [PMF.toProbDist_apply, hz]))⟩, rfl⟩
  rw [hcoeff_eq]
  have hnot1 : pmfFourierCoeff (pmfSubLinComb m μ s) ψ ≠ 1 := fun hone ↦
    hψ₀ (AddChar.eq_one_iff.mpr fun h ↦ by
      have hker : π ≤ AddMonoidHom.ker ψ.toAddMonoidHom := (AddSubgroup.closure_le _).mpr fun x hx ↦
        (pmfFourierCoeff_eq_one_iff (pmfSubLinComb m μ s) ψ).mp hone x hx
      simpa [hψ_ext h] using hker h.2)
  exact ((hdich ψ).resolve_left hnot1).trans (div_le_div_of_nonneg_left hε
    (Nat.cast_pos.mpr Nat.card_pos) (by exact_mod_cast AddSubgroup.card_le_card_addGroup (H := π)))

/-- **Iterative index-discarding lemma** (`Main_File.tex` §3.5, `eqn:sumrv`, lines 2154–2206):
there exist `ℐ : Finset (Fin n)` with `ℐ.card ≤ T * Nat.card M` and `π : AddSubgroup M` such that
every Fourier coefficient of `pmfSubLinComb m μ ℐᶜ` is `1` or has norm `≤ ε / |M|`,
`pmfSubLinComb m μ ℐᶜ` is `ε`-equidistributed on `π = AddSubgroup.closure (...)`, and
`(∀ s ∈ μ.support, s • m i ∈ π) ↔ i ∉ ℐ`. -/
theorem exists_index_subset_c3 {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [Finite M] {μ : PMF R} (h0 : (0 : R) ∈ μ.support) {ε : ℝ} (hε : 0 < ε) {T : ℕ} (hTpos : 0 < T)
    (hT : ∀ (x : M) (ψ : AddChar M ℂ), pmfFourierCoeff (μ.map (· • x)) ψ = 1 ∨
      ‖pmfFourierCoeff (μ.map (· • x)) ψ‖ < (ε / (Nat.card M : ℝ)) ^ ((T : ℝ)⁻¹))
    {n : ℕ} (m : Fin n → M) :
    ∃ (ℐ : Finset (Fin n)) (π : AddSubgroup M),
      ℐ.card ≤ T * Nat.card M ∧ π = AddSubgroup.closure (pmfSubLinComb m μ ℐᶜ).support ∧
      (∀ ψ : AddChar M ℂ, pmfFourierCoeff (pmfSubLinComb m μ ℐᶜ) ψ = 1 ∨
        ‖pmfFourierCoeff (pmfSubLinComb m μ ℐᶜ) ψ‖ ≤ ε / (Nat.card M : ℝ)) ∧
      IsEpsEquidistributedOnSubgroup ε π (pmfSubLinComb m μ ℐᶜ) ∧
      ∀ i : Fin n, (∀ s ∈ μ.support, s • m i ∈ π) ↔ i ∉ ℐ := by
  classical
  cases nonempty_fintype M
  let sub (𝒥 : Finset (Fin n)) := AddSubgroup.closure (pmfSubLinComb m μ 𝒥ᶜ).support
  have hstep : ∀ k : ℕ, ∀ 𝒥 : Finset (Fin n), Nat.card (sub 𝒥) = k →
      (∀ i : Fin n, (∀ s ∈ μ.support, s • m i ∈ sub 𝒥) ↔ i ∉ 𝒥) →
      ∃ ℐ : Finset (Fin n), ℐ.card ≤ 𝒥.card + T * (k - 1) ∧
        (∀ ψ : AddChar M ℂ, pmfFourierCoeff (pmfSubLinComb m μ ℐᶜ) ψ = 1 ∨
          ‖pmfFourierCoeff (pmfSubLinComb m μ ℐᶜ) ψ‖ ≤ ε / (Nat.card M : ℝ)) ∧
        ∀ i : Fin n, (∀ s ∈ μ.support, s • m i ∈ sub ℐ) ↔ i ∉ ℐ := fun k ↦ by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro 𝒥 hk hinv
      by_cases hdone : ∀ ψ : AddChar M ℂ, pmfFourierCoeff (pmfSubLinComb m μ 𝒥ᶜ) ψ = 1 ∨
          ‖pmfFourierCoeff (pmfSubLinComb m μ 𝒥ᶜ) ψ‖ ≤ ε / (Nat.card M : ℝ)
      · exact ⟨𝒥, Nat.le_add_right _ _, hdone, hinv⟩
      · push Not at hdone; obtain ⟨ψ, hψ_ne1, hψ_gt⟩ := hdone
        have hψ_lt1 : ‖pmfFourierCoeff (pmfSubLinComb m μ 𝒥ᶜ) ψ‖ < 1 :=
          lt_of_le_of_ne (norm_pmfFourierCoeff_le_one _ _) fun hnorm ↦ hψ_ne1
            ((norm_pmfFourierCoeff_eq_one_iff (zero_mem_support_pmfLinComb _ h0) ψ).mp hnorm)
        have hδ_pos : 0 < ε / (Nat.card M : ℝ) := div_pos hε (Nat.cast_pos.mpr Nat.card_pos)
        let B := 𝒥ᶜ.filter fun i ↦ pmfFourierCoeff (μ.map (· • m i)) ψ ≠ 1
        have hB_ne : B.Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
          exact hψ_ne1 (pmfFourierCoeff_pmfSubLinComb m μ 𝒥ᶜ ψ ▸ Finset.prod_eq_one fun i hi ↦
            by_contra fun hi1 ↦ Finset.notMem_empty i (he ▸ Finset.mem_filter.mpr ⟨hi, hi1⟩))
        have hB_card : B.card ≤ T := by
          by_contra hgt; push Not at hgt
          have hrest : ∏ i ∈ 𝒥ᶜ.filter (fun i ↦ ¬ pmfFourierCoeff (μ.map (· • m i)) ψ ≠ 1),
              ‖pmfFourierCoeff (μ.map (· • m i)) ψ‖ = 1 := Finset.prod_eq_one fun i hi ↦ by
            rw [not_not.mp (Finset.mem_filter.mp hi).2, norm_one]
          have hprod_eq : ‖pmfFourierCoeff (pmfSubLinComb m μ 𝒥ᶜ) ψ‖ =
              ∏ i ∈ B, ‖pmfFourierCoeff (μ.map (· • m i)) ψ‖ := by
            rw [pmfFourierCoeff_pmfSubLinComb, norm_prod, ← Finset.prod_filter_mul_prod_filter_not
              𝒥ᶜ (fun i ↦ pmfFourierCoeff (μ.map (· • m i)) ψ ≠ 1), hrest, mul_one]
          have hbd : ∏ i ∈ B, ‖pmfFourierCoeff (μ.map (· • m i)) ψ‖ ≤ ε / (Nat.card M : ℝ) := by
            refine ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦
              ((hT (m i) ψ).resolve_left (Finset.mem_filter.mp hi).2).le).trans_eq
              (Finset.prod_const _)).trans ((pow_le_pow_of_le_one (Real.rpow_nonneg hδ_pos.le _)
                (Real.rpow_le_one hδ_pos.le (hψ_gt.trans hψ_lt1).le
                  (inv_nonneg.mpr (Nat.cast_nonneg T))) hgt.le).trans_eq ?_)
            rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hTpos.ne'), Real.rpow_one]
          linarith [hprod_eq ▸ hbd]
        let 𝒥' := 𝒥 ∪ B
        have hker_le : sub 𝒥' ≤ AddMonoidHom.ker ψ.toAddMonoidHom := by
          rw [AddSubgroup.closure_le, support_pmfSubLinComb_subset_addSubgroup_iff m h0]
          intro i hi s hs
          have h1 : pmfFourierCoeff (μ.map (· • m i)) ψ = 1 := by_contra fun hne ↦
            (Finset.mem_compl.mp hi) (Finset.mem_union_right 𝒥 (Finset.mem_filter.mpr
              ⟨Finset.mem_compl.mpr fun h ↦ (Finset.mem_compl.mp hi) (Finset.mem_union_left B h),
                hne⟩))
          exact (pmfFourierCoeff_eq_one_iff _ ψ).mp h1 _ (PMF.support_map _ _ ▸ ⟨s, hs, rfl⟩)
        have hsub_le : sub 𝒥' ≤ sub 𝒥 := by
          rw [AddSubgroup.closure_le, support_pmfSubLinComb_subset_addSubgroup_iff m h0]
          exact fun i hi ↦ (hinv i).mpr fun h ↦ (Finset.mem_compl.mp hi) (Finset.mem_union_left B h)
        have hinv' : ∀ i : Fin n, (∀ s ∈ μ.support, s • m i ∈ sub 𝒥') ↔ i ∉ 𝒥' := fun i ↦ by
          refine ⟨fun hall hi' ↦ ?_, fun hi' s hs ↦ AddSubgroup.subset_closure (by
            simpa [pmfSubLinComb_def, Finset.mem_compl.mpr hi'] using
              mem_support_pmfLinComb_of_mem_support
                (fun j ↦ if j ∈ 𝒥'ᶜ then m j else 0) h0 i hs)⟩
          rcases Finset.mem_union.mp hi' with hiJ | hiB
          · exact ((hinv i).mp fun s hs ↦ hsub_le (hall s hs)) hiJ
          · refine (Finset.mem_filter.mp hiB).2 ((pmfFourierCoeff_eq_one_iff _ ψ).mpr fun x hx ↦ ?_)
            rw [PMF.support_map] at hx; obtain ⟨s, hs, rfl⟩ := hx; exact hker_le (hall s hs)
        have hk'_lt : Nat.card (sub 𝒥') < k := by
          obtain ⟨i₀, hi₀⟩ := hB_ne
          have hne_sub : sub 𝒥' ≠ sub 𝒥 := fun heq ↦ ((hinv' i₀).mp (heq.symm ▸ (hinv i₀).mpr
            (Finset.mem_compl.mp (Finset.mem_filter.mp hi₀).1))) (Finset.mem_union_right 𝒥 hi₀)
          rw [← hk, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Fintype.card_subtype, Fintype.card_subtype]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_le (Finset.mem_filter.mp
              hx).2⟩, fun heq ↦ hne_sub (le_antisymm hsub_le fun x hx ↦ (Finset.mem_filter.mp
              (heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)).2)⟩)
        obtain ⟨ℐ, hℐ_card, hℐ_dich, hℐ_inv⟩ := ih (Nat.card (sub 𝒥')) hk'_lt 𝒥' rfl hinv'
        have hk'_pos : 1 ≤ Nat.card (sub 𝒥') := Nat.card_pos
        refine ⟨ℐ, hℐ_card.trans ((Nat.add_le_add_right ((Finset.card_union_le 𝒥 B).trans
          (Nat.add_le_add_left hB_card 𝒥.card)) _).trans ?_), hℐ_dich, hℐ_inv⟩
        calc 𝒥.card + T + T * (Nat.card (sub 𝒥') - 1)
            = 𝒥.card + T * ((Nat.card (sub 𝒥') - 1) + 1) := by ring
          _ ≤ 𝒥.card + T * (k - 1) := Nat.add_le_add_left (Nat.mul_le_mul_left T (by omega)) _
  obtain ⟨ℐ, hℐ_card, hℐ_dich, hℐ_inv⟩ := hstep (Nat.card (sub ∅)) ∅ rfl fun i ↦
    iff_of_true (fun s hs ↦ AddSubgroup.subset_closure (by
      simpa [pmfSubLinComb_def] using
        mem_support_pmfLinComb_of_mem_support (fun j ↦ if j ∈ (∅ : Finset (Fin n))ᶜ then m j else 0)
          h0 i hs)) (Finset.notMem_empty i)
  exact ⟨ℐ, sub ℐ, hℐ_card.trans (by
      simpa using Nat.mul_le_mul_left T
        ((Nat.sub_le _ _).trans (AddSubgroup.card_le_card_addGroup (H := sub ∅)))),
    rfl, hℐ_dich, isEpsEquidistributedOnSubgroup_of_dichotomy hε.le hℐ_dich, hℐ_inv⟩

/-- First part of `lem:betaepsilon` (`Main_File.tex:2231-2256`): when `0 ∈ μ.support` and
`∃ s ∈ μ.support, s • m ∉ π`, `(μ.map (· • m)).map mk'` takes both `0` and a nonzero value. -/
lemma exists_ne_zero_mem_support_smul_mod {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {μ : PMF R} (h0 : (0 : R) ∈ μ.support) (π : AddSubgroup M) {m : M}
    (hnot : ∃ s ∈ μ.support, s • m ∉ π) :
    (0 : M ⧸ π) ∈ ((μ.map (· • m)).map (QuotientAddGroup.mk' π)).support ∧
      ∃ y ∈ ((μ.map (· • m)).map (QuotientAddGroup.mk' π)).support, y ≠ 0 := by
  obtain ⟨s, hs, hsm⟩ := hnot
  exact ⟨PMF.support_map _ _ ▸ ⟨0, PMF.support_map _ _ ▸ ⟨0, h0, zero_smul R m⟩, map_zero _⟩,
    QuotientAddGroup.mk' π (s • m),
    PMF.support_map _ _ ▸ ⟨s • m, PMF.support_map _ _ ▸ ⟨s, hs, rfl⟩, rfl⟩,
    mt (QuotientAddGroup.eq_zero_iff (s • m)).mp hsm⟩

/-- Second part of `lem:betaepsilon` (`Main_File.tex:2237-2264`):
`pmfLinfNorm ((μ.map (· • m)).map mk') ≤ 1 - minNonzeroModProb R M μ`. -/
theorem pmfLinfNorm_smul_mod_le {R M : Type*} [CommRing R] [Finite R] [AddCommGroup M]
    [Module R M] [Finite M] {μ : PMF R} (h0 : (0 : R) ∈ μ.support) (π : AddSubgroup M) {m : M}
    (hnot : ∃ s ∈ μ.support, s • m ∉ π) :
    pmfLinfNorm ((μ.map (· • m)).map (QuotientAddGroup.mk' π)) ≤ 1 - minNonzeroModProb R M μ := by
  classical
  let q := QuotientAddGroup.mk' π; let ζ := (μ.map (· • m)).map q
  cases nonempty_fintype (M ⧸ π)
  obtain ⟨h0_supp, y₁, hy₁_supp, hy₁_ne⟩ := exists_ne_zero_mem_support_smul_mod h0 π hnot
  obtain ⟨y₀, _⟩ := ζ.support_nonempty
  refine csSup_le ⟨ζ.toProbDist y₀, y₀, rfl⟩ ?_; rintro _ ⟨y, rfl⟩
  obtain ⟨y', hy'_supp, hy'_ne⟩ : ∃ y' ∈ ζ.support, y' ≠ y :=
    if hy : y = 0 then ⟨y₁, hy₁_supp, hy ▸ hy₁_ne⟩ else ⟨0, h0_supp, Ne.symm hy⟩
  have hsum_le : ζ.toProbDist y + ζ.toProbDist y' ≤ 1 := by
    rw [← ζ.sum_toReal_eq_one, ← Finset.sum_pair hy'_ne.symm]
    exact Finset.sum_le_univ_sum_of_nonneg fun z ↦ ζ.toProbDist_nonneg z
  have hcomp : ζ = μ.map (fun r : R ↦ q (r • m)) := by dsimp only [ζ]; rw [PMF.map_comp]; rfl
  have hy'_mem : y' ∈ (μ.map (fun r : R ↦ q (r • m))).support := hcomp ▸ hy'_supp
  rw [PMF.support_map] at hy'_mem; obtain ⟨r₀, hr₀, hr₀_eq⟩ := hy'_mem; dsimp only at hr₀_eq
  have hq_mem : Ideal.Quotient.mk (Module.annihilator R M) r₀ ∈
      (μ.map (Ideal.Quotient.mk (Module.annihilator R M))).support :=
    PMF.support_map _ _ ▸ ⟨r₀, hr₀, rfl⟩
  have hα_le : minNonzeroModProb R M μ ≤ ζ.toProbDist y' :=
    (minNonzeroModProb_le R M μ hq_mem).trans (hcomp ▸
      pmf_map_toProbDist_le_of_fiber μ fun r hr ↦ by
        have hrm : r • m = r₀ • m := sub_eq_zero.mp (by
          rw [← sub_smul]; exact Module.mem_annihilator.mp (Ideal.Quotient.eq.mp hr) m)
        rw [hrm, hr₀_eq])
  linarith

/-- Third part of `lem:betaepsilon` (`Main_File.tex:2241-2288`): when `π` is an `R`-submodule of `M`
over a local ring `R`, `pmfLinfNorm ((μ.map (· • m)).map mk') ≤ pmfLinfNorm (residueModPMF R μ) ≤
1 - betaParam R μ`. -/
theorem pmfLinfNorm_smul_mod_le_of_submodule {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] {μ : PMF R} {π : AddSubgroup M}
    (hsub : ∃ N : Submodule R M, N.toAddSubgroup = π) {m : M}
    (hnot : ∃ s ∈ μ.support, s • m ∉ π) :
    pmfLinfNorm ((μ.map (· • m)).map (QuotientAddGroup.mk' π)) ≤
      pmfLinfNorm (residueModPMF R μ) ∧
      pmfLinfNorm (residueModPMF R μ) ≤ 1 - betaParam R μ := by
  classical
  obtain ⟨N, rfl⟩ := hsub
  let q := QuotientAddGroup.mk' N.toAddSubgroup; let ζ := (μ.map (· • m)).map q
  have hcomp : ζ = μ.map (fun r : R ↦ q (r • m)) := by dsimp only [ζ]; rw [PMF.map_comp]; rfl
  let I : Ideal R :=
    { carrier := {r : R | r • m ∈ N}, zero_mem' := by simp [N.zero_mem]
      add_mem' := fun {a b} ha hb ↦ by change (a + b) • m ∈ N; rw [add_smul]; exact N.add_mem ha hb
      smul_mem' := fun c {r} hr ↦ by change (c * r) • m ∈ N; rw [mul_smul]; exact N.smul_mem c hr }
  have hI_le : I ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal fun htop ↦ by
    obtain ⟨s, _, hsm⟩ := hnot; exact hsm (show s ∈ I from htop ▸ Submodule.mem_top)
  refine ⟨?_, by rw [betaParam_def, sub_sub_cancel]; exact le_max_left _ _⟩
  obtain ⟨y₀, _⟩ := ζ.support_nonempty
  refine csSup_le ⟨ζ.toProbDist y₀, y₀, rfl⟩ ?_; rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ ζ.support
  · have hy' : y ∈ (μ.map (fun r : R ↦ q (r • m))).support := hcomp ▸ hy
    rw [PMF.support_map] at hy'; obtain ⟨r₀, _, hr₀_eq⟩ := hy'; dsimp only at hr₀_eq
    refine le_trans ?_ (le_pmfLinfNorm (residueModPMF R μ) (IsLocalRing.residue R r₀))
    change ζ.toProbDist y ≤ (μ.map (IsLocalRing.residue R)).toProbDist (IsLocalRing.residue R r₀)
    rw [hcomp]; refine pmf_map_toProbDist_le_of_fiber μ fun r hr ↦ ?_
    have hres := (IsLocalRing.residue_eq_zero_iff (r - r₀)).mpr (hI_le (show (r - r₀) • m ∈ N by
      rw [sub_smul]; exact QuotientAddGroup.eq_iff_sub_mem.mp (hr.trans hr₀_eq.symm)))
    rw [map_sub, sub_eq_zero] at hres; exact hres
  · change (ζ y).toReal ≤ _
    rw [(ζ.apply_eq_zero_iff y).mpr hy, ENNReal.toReal_zero]; exact pmfLinfNorm_nonneg _

/-- **Auxiliary $\mathcal{C}_3$ theorem** (`Main_File.tex` §3.5, `thm:auxcthree`, lines 2119–2143):
for `m ∈ tupleClassC3 R M μ ε n` (`0, 1 ∈ μ.support`, `ε > 0`, Fourier gap `T > 0`), there exists
`π : AddSubgroup M` with `pmfLinfNorm (pmfLinComb m μ) ≤ (1 - α) * (1 + ε) / |π|`, strengthened to
`1 - β` when `π` is an `R`-submodule, and `badSupportCount m μ π ≤ T * |M|`. -/
theorem exists_subgroup_bound_of_mem_tupleClassC3 {R M : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [AddCommGroup M] [Module R M] [Finite M] {μ : PMF R}
    (h0 : (0 : R) ∈ μ.support) (h1 : (1 : R) ∈ μ.support) {ε : ℝ} (hε : 0 < ε)
    {T : ℕ} (hTpos : 0 < T)
    (hT : ∀ (x : M) (ψ : AddChar M ℂ), pmfFourierCoeff (μ.map (· • x)) ψ = 1 ∨
      ‖pmfFourierCoeff (μ.map (· • x)) ψ‖ < (ε / (Nat.card M : ℝ)) ^ ((T : ℝ)⁻¹))
    {n : ℕ} {m : Fin n → M} (hm : m ∈ tupleClassC3 R M μ ε n) :
    ∃ π : AddSubgroup M,
      pmfLinfNorm (pmfLinComb m μ) ≤
        (1 - minNonzeroModProb R M μ) * (1 + ε) / (Nat.card π : ℝ) ∧
      ((∃ N : Submodule R M, N.toAddSubgroup = π) →
        pmfLinfNorm (pmfLinComb m μ) ≤ (1 - betaParam R μ) * (1 + ε) / (Nat.card π : ℝ)) ∧
      badSupportCount m μ π ≤ T * Nat.card M ∧
      Nat.card {i : Fin n // m i ∉ π} ≤ T * Nat.card M := by
  classical
  obtain ⟨ℐ, π, hℐ_card, _, hℐ_dich, hℐ_equi, hℐ_inv⟩ := exists_index_subset_c3 h0 hε hTpos hT m
  obtain ⟨i₀, hi₀⟩ : ℐ.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; obtain ⟨_, ψ, hψ_gt, hψ_lt⟩ := hm
    have hfull : pmfSubLinComb m μ ℐᶜ = pmfLinComb m μ := by
      rw [he, Finset.compl_empty, pmfSubLinComb_univ]
    rcases hℐ_dich ψ with h1c | hlec <;> rw [hfull] at *
    · simp [h1c] at hψ_lt
    · linarith
  have hdecomp : pmfLinComb m μ = (pmfSubLinComb m μ ℐ).addConv (pmfSubLinComb m μ ℐᶜ) := by
    rw [← pmfSubLinComb_union_of_disjoint m μ disjoint_compl_right, Finset.union_compl,
      pmfSubLinComb_univ]
  have hsplit_I : pmfSubLinComb m μ ℐ =
      (μ.map (· • m i₀)).addConv (pmfSubLinComb m μ (ℐ.erase i₀)) := by
    conv_lhs => rw [← Finset.insert_erase hi₀]
    rw [← Finset.singleton_union, pmfSubLinComb_union_of_disjoint m μ
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ ℐ)), pmfSubLinComb_singleton]
  have hlinf_le_quot : pmfLinfNorm (pmfLinComb m μ) ≤
      pmfLinfNorm ((μ.map (· • m i₀)).map (QuotientAddGroup.mk' π)) * (1 + ε) /
        (Nat.card π : ℝ) := by
    obtain ⟨g₀, _⟩ := (pmfLinComb m μ).support_nonempty
    refine csSup_le ⟨(pmfLinComb m μ).toProbDist g₀, g₀, rfl⟩ ?_; rintro _ ⟨g, rfl⟩; rw [hdecomp]
    have hq_le : ((pmfSubLinComb m μ ℐ).map (QuotientAddGroup.mk' π)).toProbDist
        (QuotientAddGroup.mk' π g) ≤
        pmfLinfNorm ((μ.map (· • m i₀)).map (QuotientAddGroup.mk' π)) := (le_pmfLinfNorm _ _).trans
      (by
        rw [hsplit_I, PMF.map_addConv_hom (QuotientAddGroup.mk' π).map_add]
        exact pmfLinfNorm_pmfAddConv_le_left _ _)
    exact (pmfAddConv_apply_le_of_isEpsEquidistributedOnSubgroup hε.le hℐ_equi g).trans
      ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq_le (Nat.cast_nonneg _))
        (by linarith)).trans_eq (by ring))
  have hnot_i₀ : ∃ s ∈ μ.support, s • m i₀ ∉ π := by
    have h := (not_congr (hℐ_inv i₀)).mpr (not_not.mpr hi₀); push Not at h; exact h
  have hbad_eq : badSupportCount m μ π = ℐ.card := by
    rw [badSupportCount_eq_card_filter]; refine congr_arg Finset.card (Finset.ext fun i ↦ ?_)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (not_congr (hℐ_inv i)).trans not_not
  have hnotMem_le : Nat.card {i : Fin n // m i ∉ π} ≤ badSupportCount m μ π :=
    Nat.card_le_card_of_injective (fun x : {i : Fin n // m i ∉ π} ↦
      (⟨x.1, fun hall ↦ x.2 (by simpa using hall 1 h1)⟩ :
        {i : Fin n // ¬ ∀ s ∈ μ.support, s • m i ∈ π}))
      fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab)
  refine ⟨π, hlinf_le_quot.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pmfLinfNorm_smul_mod_le h0 π hnot_i₀) (by linarith)) (Nat.cast_nonneg _)), fun hsub ↦ ?_,
    hbad_eq ▸ hℐ_card, hnotMem_le.trans (hbad_eq ▸ hℐ_card)⟩
  have hβ := pmfLinfNorm_smul_mod_le_of_submodule hsub hnot_i₀
  exact hlinf_le_quot.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hβ.1.trans hβ.2) (by linarith)) (Nat.cast_nonneg _))

end IndexDiscardingAndAuxC3

section CombinatorialAndMainC3

private noncomputable def combConst (M : Type*) (ε : ℝ) (T : ℕ) : ℝ :=
  ((T * Nat.card M + 1 : ℕ) : ℝ) * (max 1 ε⁻¹) ^ (T * Nat.card M) *
    (Nat.card M : ℝ) ^ (T * Nat.card M)
private lemma combConst_pos (M : Type*) [Nonempty M] [Finite M] (ε : ℝ) (T : ℕ) :
    0 < combConst M ε T := by
  have : (0 : ℝ) < max 1 ε⁻¹ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have : (0 : ℝ) < (Nat.card M : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  unfold combConst; positivity
private lemma choose_le_const_mul_one_add_pow {ε : ℝ} (hε : 0 < ε) (K n j : ℕ) (hj : j ≤ K) :
    (n.choose j : ℝ) ≤ (max 1 ε⁻¹) ^ K * (1 + ε) ^ n := by
  by_cases hjn : j ≤ n
  · have h1 : (n.choose j : ℝ) ≤ (ε⁻¹) ^ j * (1 + ε) ^ n := by
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hε j), add_comm, add_pow]
      simpa [mul_comm] using Finset.single_le_sum
        (f := fun k : ℕ ↦ ε ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ))
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (inv_nonneg.mpr hε.le) (le_max_right _ _) j).trans
        (pow_le_pow_right₀ (le_max_left _ _) hj)) (pow_nonneg (by linarith) n))
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjn), Nat.cast_zero]; positivity
private lemma card_combinatorialSet_le_stabilizer {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [Finite M] {μ : PMF R} {ε : ℝ} (hε : 0 < ε) (T n : ℕ) (π : AddSubgroup M) :
    (Nat.card {m : Fin n → M // badSupportCount m μ π ≤ T * Nat.card M} : ℝ) ≤
      combConst M ε T * (1 + ε) ^ n * (Nat.card {x : M // ∀ s ∈ μ.support, s • x ∈ π} : ℝ) ^ n := by
  classical
  cases nonempty_fintype M
  let K := T * Nat.card M; let stab : Set M := {x | ∀ s ∈ μ.support, s • x ∈ π}
  have _ : Fintype stab := Subtype.fintype _
  let bad (m : Fin n → M) := Finset.univ.filter fun i ↦ ¬ ∀ s ∈ μ.support, s • m i ∈ π
  let E := Finset.univ.filter fun m : Fin n → M ↦ (bad m).card ≤ K
  let fiber (B : Finset (Fin n)) := Finset.univ.filter fun m : Fin n → M ↦ ∀ i ∉ B, m i ∈ stab
  have hcard_E : Nat.card {m : Fin n → M // badSupportCount m μ π ≤ K} = E.card := by
    simp_rw [badSupportCount_eq_card_filter]; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hE_sub : E ⊆ ((Finset.range (K + 1)).biUnion fun j ↦
      (Finset.univ.powersetCard j).biUnion fiber) := fun m hm ↦ Finset.mem_biUnion.mpr
    ⟨(bad m).card, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hm).2),
      Finset.mem_biUnion.mpr ⟨bad m, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ not_not.mp fun hnot ↦
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)⟩⟩⟩
  have hfiber_card : ∀ B : Finset (Fin n),
      (fiber B).card = Nat.card M ^ B.card * Nat.card stab ^ (n - B.card) := fun B ↦ by
    let e : {m : Fin n → M // m ∈ fiber B} ≃ (B → M) × ((Bᶜ : Finset (Fin n)) → stab) :=
      { toFun := fun m ↦ (fun i ↦ m.1 i.1, fun i ↦ ⟨m.1 i.1,
          (Finset.mem_filter.mp m.2).2 i.1 (Finset.mem_compl.mp i.2)⟩)
        invFun := fun p ↦ ⟨fun i ↦
          if hi : i ∈ B then p.1 ⟨i, hi⟩ else (p.2 ⟨i, Finset.mem_compl.mpr hi⟩).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [hi]⟩⟩
        left_inv := fun m ↦ Subtype.ext (funext fun i ↦ by by_cases hi : i ∈ B <;> simp [hi])
        right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp [i.2])
          (funext fun i ↦ Subtype.ext (by simp [Finset.mem_compl.mp i.2])) }
    simpa [Fintype.card_coe, Finset.card_compl, Nat.card_eq_fintype_card] using Fintype.card_congr e
  have hnat_le : E.card ≤ ∑ j ∈ Finset.range (K + 1),
      n.choose j * (Nat.card M ^ j * Nat.card stab ^ (n - j)) :=
    (((Finset.card_le_card hE_sub).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun j _ ↦ Finset.card_biUnion_le)).trans_eq
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_congr rfl fun B hB ↦ by
            rw [hfiber_card B, (Finset.mem_powersetCard.mp hB).2],
          Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul])
  have hstab_pos : 1 ≤ Nat.card stab :=
    @Nat.card_pos stab ⟨⟨0, fun s _ ↦ by simp [π.zero_mem]⟩⟩ _
  rw [hcard_E]
  calc (E.card : ℝ)
      ≤ ∑ j ∈ Finset.range (K + 1),
          (n.choose j : ℝ) * ((Nat.card M : ℝ) ^ j * (Nat.card stab : ℝ) ^ (n - j)) := by
        exact_mod_cast hnat_le
    _ ≤ ∑ _ ∈ Finset.range (K + 1), ((max 1 ε⁻¹) ^ K * (1 + ε) ^ n) *
          ((Nat.card M : ℝ) ^ K * (Nat.card stab : ℝ) ^ n) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul
          (choose_le_const_mul_one_add_pow hε K n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast Nat.card_pos)
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
            (pow_le_pow_right₀ (by exact_mod_cast hstab_pos) (Nat.sub_le n j)) (by positivity)
            (by positivity)) (by positivity) (by positivity)
    _ = combConst M ε T * (1 + ε) ^ n * (Nat.card stab : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, combConst]; ring
private lemma card_stab_le_card {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [Finite M] {μ : PMF R} (h1 : (1 : R) ∈ μ.support) (π : AddSubgroup M) :
    Nat.card {x : M // ∀ r ∈ μ.support, r • x ∈ π} ≤ Nat.card π :=
  Nat.card_le_card_of_injective
    (fun x : {x : M // ∀ r ∈ μ.support, r • x ∈ π} ↦ (⟨x.1, by simpa using x.2 1 h1⟩ : π))
    fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab)
private lemma card_comb_le_of_stab_le {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [Finite M] {μ : PMF R} {ε : ℝ} (hε : 0 < ε) (T n : ℕ) (π : AddSubgroup M) {s : ℝ}
    (hs : (Nat.card {x : M // ∀ r ∈ μ.support, r • x ∈ π} : ℝ) ≤ s) :
    (Nat.card {m : Fin n → M // badSupportCount m μ π ≤ T * Nat.card M} : ℝ) ≤
      combConst M ε T * (1 + ε) ^ n * s ^ n :=
  (card_combinatorialSet_le_stabilizer hε T n π).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hs n)
    (mul_nonneg (combConst_pos M ε T).le (pow_nonneg (by linarith) n)))

/-- **First combinatorial bound** (`Main_File.tex` §3.5, `eqn:combinatorialbound`, lines 2403–2412):
there exists `C > 0` (depending only on `ε`, `M`, `T`) such that for all `μ` with `1 ∈ μ.support`,
all `n : ℕ`, and all `π : AddSubgroup M`,
`Nat.card {m : Fin n → M // badSupportCount m μ π ≤ T * |M|} ≤ C * (1 + ε) ^ n * |π| ^ n`. -/
theorem card_combinatorialSet_le {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [Finite M] {ε : ℝ} (hε : 0 < ε) (T : ℕ) :
    ∃ C > 0, ∀ (μ : PMF R), (1 : R) ∈ μ.support → ∀ (n : ℕ) (π : AddSubgroup M),
      (Nat.card {m : Fin n → M // badSupportCount m μ π ≤ T * Nat.card M} : ℝ) ≤
        C * (1 + ε) ^ n * (Nat.card π : ℝ) ^ n :=
  ⟨combConst M ε T, combConst_pos M ε T, fun _ h1 n π ↦
    card_comb_le_of_stab_le hε T n π (by exact_mod_cast card_stab_le_card h1 π)⟩

/-- **Second combinatorial bound (repaired)** (`Main_File.tex` §3.5, `eqn:combinatorialboundtwo`,
lines 2413–2423, 2448–2450): when `π` is *not* an `R`-submodule, `1 ∈ μ.support`, and
`Subring.closure μ.support = ⊤`, the number of tuples with `badSupportCount m μ π ≤ T * |M|` is at
most `C * (1 + ε) ^ n * (|π| / char(R / 𝔪)) ^ n`. -/
theorem card_combinatorialSet_le_of_not_submodule {R M : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [AddCommGroup M] [Module R M] [Finite M] {ε : ℝ} (hε : 0 < ε) (T : ℕ) :
    ∃ C > 0, ∀ (μ : PMF R), (1 : R) ∈ μ.support → Subring.closure μ.support = ⊤ →
      ∀ (n : ℕ) (π : AddSubgroup M), (¬ ∀ (r : R) (x : M), x ∈ π → r • x ∈ π) →
      (Nat.card {m : Fin n → M // badSupportCount m μ π ≤ T * Nat.card M} : ℝ) ≤
        C * (1 + ε) ^ n *
          ((Nat.card π : ℝ) / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ n := by
  have _ : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  have hp_pos : (0 : ℝ) < (ringChar (IsLocalRing.ResidueField R) : ℝ) := by
    exact_mod_cast (CharP.prime_ringChar (IsLocalRing.ResidueField R)).pos
  exact ⟨combConst M ε T, combConst_pos M ε T, fun _ h1 hgen n π hnot ↦
    card_comb_le_of_stab_le hε T n π ((le_div_iff₀ hp_pos).mpr
      (by exact_mod_cast card_stabilizer_mul_char_le h1 hgen hnot))⟩

/-- **Counterexample to the printed submodule condition in `eqn:combinatorialboundtwo`**
(`Main_File.tex` lines 2413–2423): on `R = ZMod 2`, `M = ZMod 2`, `μ = uniformOfFinite (ZMod 2)`
(satisfying all standing hypotheses), and `π = ⊤` (which IS an `R`-submodule), for every
`0 < ε < 1`, `C > 0`, and `T : ℕ`, there exists `n : ℕ` where the combinatorial set cardinality
(`2 ^ n`) strictly exceeds `C * (1 + ε) ^ n * (Nat.card π / char(R / 𝔪)) ^ n`. -/
theorem counterexample_combinatorialboundtwo_submodule :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let μ : PMF (ZMod 2) := uniformOfFinite (ZMod 2)
    let π : AddSubgroup (ZMod 2) := ⊤
    (0 : ZMod 2) ∈ μ.support ∧ (1 : ZMod 2) ∈ μ.support ∧
      NotIdealCosetSupported (ZMod 2) μ ∧ NotAffineSubringSupported (ZMod 2) μ ∧
      (∃ N : Submodule (ZMod 2) (ZMod 2), N.toAddSubgroup = π) ∧
      ∀ {ε C : ℝ}, 0 < ε → ε < 1 → 0 < C → ∀ T : ℕ, ∃ n : ℕ,
        C * (1 + ε) ^ n *
            ((Nat.card π : ℝ) / (ringChar (IsLocalRing.ResidueField (ZMod 2)) : ℝ)) ^ n <
          (Nat.card {m : Fin n → ZMod 2 // badSupportCount m μ π ≤ T * Nat.card (ZMod 2)} :
            ℝ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let μ : PMF (ZMod 2) := uniformOfFinite (ZMod 2); let π : AddSubgroup (ZMod 2) := ⊤
  have hsupp : ∀ r : ZMod 2, r ∈ μ.support := fun r ↦ by
    rw [PMF.mem_support_iff, uniformOfFinite_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hchar : ringChar (IsLocalRing.ResidueField (ZMod 2)) = 2 := by
    rw [ringChar.eq_iff]; refine ⟨fun k ↦ ?_⟩
    rw [show ((k : ℕ) : IsLocalRing.ResidueField (ZMod 2)) =
      IsLocalRing.residue (ZMod 2) (k : ZMod 2) by simp, ← map_zero (IsLocalRing.residue (ZMod 2)),
      (IsLocalRing.residue (ZMod 2)).injective.eq_iff, ZMod.natCast_eq_zero_iff]
  have hcard_π : Nat.card π = 2 := by
    rw [Nat.card_congr (AddSubgroup.topEquiv (G := ZMod 2)).toEquiv, Nat.card_zmod]
  refine ⟨hsupp 0, hsupp 1,
    notIdealCosetSupported_iff_exists_isUnit_sub.mpr ⟨0, hsupp 0, 1, hsupp 1, by simp⟩,
    notAffineSubringSupported_zmod 2 μ, ⟨⊤, rfl⟩, fun {ε C} hε hε1 hC T ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hC) (show (1 + ε) / 2 < 1 by linarith)
  refine ⟨n, ?_⟩
  have hcard_comb : Nat.card {m : Fin n → ZMod 2 //
      badSupportCount m μ π ≤ T * Nat.card (ZMod 2)} = 2 ^ n := by
    have htriv : ∀ m : Fin n → ZMod 2, badSupportCount m μ π ≤ T * Nat.card (ZMod 2) := fun m ↦ by
      have _ : IsEmpty {i : Fin n // ¬ ∀ s ∈ μ.support, s • m i ∈ π} :=
        ⟨fun ⟨_, h⟩ ↦ h fun _ _ ↦ AddSubgroup.mem_top _⟩
      rw [badSupportCount_def, Nat.card_of_isEmpty]; exact Nat.zero_le _
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv htriv), Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  rw [hcard_comb, hcard_π, hchar, Nat.cast_pow, Nat.cast_ofNat, div_self two_ne_zero, one_pow,
    mul_one]; rw [div_pow, div_lt_iff₀ (pow_pos two_pos n)] at hn
  have hmul := mul_lt_mul_of_pos_left hn hC; rwa [mul_inv_cancel_left₀ hC.ne'] at hmul

/-- **Main $\mathcal{C}_3$ bound** (`Main_File.tex` §3.5, `thm:maincthreetheorem`, lines 1985–1993):
for finite local `R`, finite `R`-module `M`, `u : ℤ`, `ε > 0`, and `ν : PMF (R ⧸ ann(M))` with
`0 ∈ ν.support`, there exists `C > 0` (depending only on `u, ε, M, ν`) such that for every
`μ : PMF R` with `μ mod ann(M) = ν`, `0, 1 ∈ μ.support`, `Subring.closure μ.support = ⊤`, and all
`n k : ℕ` with `(k : ℤ) = (n : ℤ) + u`,
`∑' m : tupleClassC3 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k ≤
  C * (1 + ε) ^ (2 * (n : ℤ) + u) * (1 - betaParam R μ) ^ k`. -/
theorem sum_tupleClassC3_pmfLinfNorm_pow_le {R M : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [AddCommGroup M] [Module R M] [Finite M] (u : ℤ) {ε : ℝ} (hε : 0 < ε)
    (ν : PMF (R ⧸ Module.annihilator R M))
    (h0ν : (0 : R ⧸ Module.annihilator R M) ∈ ν.support) :
    ∃ C > 0, ∀ (μ : PMF R),
      μ.map (Ideal.Quotient.mk (Module.annihilator R M)) = ν →
      (0 : R) ∈ μ.support → (1 : R) ∈ μ.support → Subring.closure μ.support = ⊤ →
      ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      (∑' m : tupleClassC3 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k) ≤
        C * (1 + ε) ^ (2 * (n : ℤ) + u) * (1 - betaParam R μ) ^ k := by
  classical
  have _ : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  let p := ringChar (IsLocalRing.ResidueField R)
  have hp : p.Prime := CharP.prime_ringChar (IsLocalRing.ResidueField R)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  obtain ⟨T, hTpos, hT⟩ := exists_fourier_gap_nat (M := M) hε ν h0ν
  let Ccomb := combConst M ε T
  have hCcomb_pos : 0 < Ccomb := combConst_pos M ε T
  let C : ℝ := (Nat.card (AddSubgroup M) : ℝ) * Ccomb * (Nat.card M : ℝ) ^ u.natAbs *
    (p : ℝ) ^ u.natAbs
  have hC_pos : 0 < C := by
    have : (0 : ℝ) < (Nat.card (AddSubgroup M) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have : (0 : ℝ) < (Nat.card M : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    positivity
  refine ⟨C, hC_pos, fun μ hμ h0 h1 hgen n k hkn ↦ ?_⟩
  cases nonempty_fintype M
  have _ : Fintype (AddSubgroup M) := Fintype.ofFinite _
  have _ : Fintype (tupleClassC3 R M μ ε n) := Subtype.fintype _; rw [tsum_fintype]
  let b := 1 - betaParam R μ
  have hb_eq : b = maxEntryBound R μ := by simp [b, betaParam_def]
  have hp_inv_le_b : (p : ℝ)⁻¹ ≤ b := hb_eq ▸ le_max_right _ _
  have hb_pos : 0 < b := lt_of_lt_of_le (inv_pos.mpr hp_pos) hp_inv_le_b
  have hb_le1 : b ≤ 1 := hb_eq ▸ max_le (pmfLinfNorm_le_one _) (inv_le_one_of_one_le₀ hp_ge1)
  have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
  have h1e_zpow : (1 + ε) ^ n * (1 + ε) ^ k = (1 + ε) ^ (2 * (n : ℤ) + u) := by
    rw [← zpow_natCast (1 + ε) n, ← zpow_natCast (1 + ε) k, ← zpow_add₀ h1e_pos.ne', hkn]
    congr 1; ring
  have hbn_le : b ^ n ≤ (p : ℝ) ^ u.natAbs * b ^ k := by
    rw [← zpow_natCast b n, ← zpow_natCast b k, show (n : ℤ) = (-u) + (k : ℤ) by omega,
      zpow_add₀ hb_pos.ne']
    refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hb_pos.le _)
    rcases le_or_gt 0 (-u) with hu | hu
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hu
      rw [hm, zpow_natCast]; exact (pow_le_one₀ hb_pos.le hb_le1).trans (one_le_pow₀ hp_ge1)
    · rw [show (-u : ℤ) = -(u.natAbs : ℤ) by rw [Int.natAbs_of_nonneg (by omega)], zpow_neg,
        zpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hb_pos.le)
        ((inv_le_comm₀ hb_pos hp_pos).mpr hp_inv_le_b) _
  have hpi_pow : ∀ π : AddSubgroup M, (Nat.card π : ℝ) ^ n / (Nat.card π : ℝ) ^ k ≤
      (Nat.card M : ℝ) ^ u.natAbs := fun π ↦ by
    have hpi_pos : (0 : ℝ) < (Nat.card π : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    rw [← zpow_natCast (Nat.card π : ℝ) n, ← zpow_natCast (Nat.card π : ℝ) k,
      ← zpow_sub₀ hpi_pos.ne', hkn, sub_add_cancel_left]
    exact ((zpow_le_zpow_right₀ (by exact_mod_cast Nat.card_pos)
      (Int.le_natAbs.trans_eq (by rw [Int.natAbs_neg]))).trans_eq (zpow_natCast _ _)).trans
      (pow_le_pow_left₀ hpi_pos.le (by exact_mod_cast AddSubgroup.card_le_card_addGroup (H := π)) _)
  let isMod (π : AddSubgroup M) : Prop := ∃ N : Submodule R M, N.toAddSubgroup = π
  let bound (π : AddSubgroup M) : ℝ :=
    if isMod π then (b * (1 + ε) / (Nat.card π : ℝ)) ^ k
    else ((1 - minNonzeroModProb R M μ) * (1 + ε) / (Nat.card π : ℝ)) ^ k
  have hα_nn : 0 ≤ 1 - minNonzeroModProb R M μ := sub_nonneg.mpr (minNonzeroModProb_le_one R M μ)
  have hbd_nn : ∀ π : AddSubgroup M, 0 ≤ bound π := fun π ↦ by
    dsimp [bound]; split_ifs <;> positivity
  let inComb (π : AddSubgroup M) (m : Fin n → M) : Prop := badSupportCount m μ π ≤ T * Nat.card M
  have hsum_le : ∑ m : tupleClassC3 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k ≤
      ∑ π : AddSubgroup M, (Nat.card {m : Fin n → M // inComb π m} : ℝ) * bound π :=
    calc ∑ m : tupleClassC3 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k
        ≤ ∑ m : tupleClassC3 R M μ ε n, ∑ π : AddSubgroup M,
            if inComb π m.1 then bound π else 0 := Finset.sum_le_sum fun m _ ↦ by
          obtain ⟨π₀, hαb, hβb, hcomb_m, _⟩ :=
            exists_subgroup_bound_of_mem_tupleClassC3 h0 h1 hε hTpos (hT μ hμ) m.2
          have hpow_le : pmfLinfNorm (pmfLinComb m.1 μ) ^ k ≤ bound π₀ := by
            dsimp only [bound]; split_ifs with hmod
            · exact pow_le_pow_left₀ (pmfLinfNorm_nonneg _) (hβb hmod) k
            · exact pow_le_pow_left₀ (pmfLinfNorm_nonneg _) hαb k
          have hsel : (if inComb π₀ m.1 then bound π₀ else 0) = bound π₀ :=
            ite_eq_left_iff.mpr fun h ↦ (h hcomb_m).elim
          exact hpow_le.trans (hsel ▸ Finset.single_le_sum
            (f := fun π : AddSubgroup M ↦ if inComb π m.1 then bound π else 0)
            (fun π _ ↦ by split_ifs <;> [exact hbd_nn π; exact le_rfl]) (Finset.mem_univ π₀))
      _ = ∑ π : AddSubgroup M, ∑ m : tupleClassC3 R M μ ε n,
            if inComb π m.1 then bound π else 0 := Finset.sum_comm
      _ ≤ ∑ π : AddSubgroup M, ∑ m : Fin n → M, if inComb π m then bound π else 0 :=
          Finset.sum_le_sum fun π _ ↦ by
            rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ tupleClassC3 R M μ ε n)) (by simp)
              (fun m : Fin n → M ↦ if inComb π m then bound π else 0)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              split_ifs <;> [exact hbd_nn π; exact le_rfl]
      _ = ∑ π : AddSubgroup M, (Nat.card {m : Fin n → M // inComb π m} : ℝ) * bound π :=
          Finset.sum_congr rfl fun π _ ↦ by
            rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
            congr 1; exact_mod_cast (Fintype.card_subtype _).symm.trans
              (Nat.card_eq_fintype_card (α := {m : Fin n → M // inComb π m})).symm
  have hcombine : ∀ (π : AddSubgroup M) {d r : ℝ}, 0 < d → 0 ≤ r →
      (Nat.card {m : Fin n → M // inComb π m} : ℝ) ≤
        Ccomb * (1 + ε) ^ n * ((Nat.card π : ℝ) / d) ^ n →
      bound π = (r * (1 + ε) / (Nat.card π : ℝ)) ^ k →
      (d⁻¹) ^ n * r ^ k ≤ (p : ℝ) ^ u.natAbs * b ^ k →
      (Nat.card {m : Fin n → M // inComb π m} : ℝ) * bound π ≤
        Ccomb * (Nat.card M : ℝ) ^ u.natAbs * (p : ℝ) ^ u.natAbs *
          (1 + ε) ^ (2 * (n : ℤ) + u) * b ^ k := fun π {d r} hd hr hcomb hbd hrate ↦ by
    rw [hbd]
    calc _ ≤ (Ccomb * (1 + ε) ^ n * ((Nat.card π : ℝ) / d) ^ n) *
            (r * (1 + ε) / (Nat.card π : ℝ)) ^ k := mul_le_mul_of_nonneg_right hcomb (by positivity)
      _ = Ccomb * ((Nat.card π : ℝ) ^ n / (Nat.card π : ℝ) ^ k) * ((1 + ε) ^ n * (1 + ε) ^ k) *
            ((d⁻¹) ^ n * r ^ k) := by rw [div_pow, div_pow, mul_pow, inv_pow]; ring
      _ ≤ Ccomb * (Nat.card M : ℝ) ^ u.natAbs * (1 + ε) ^ (2 * (n : ℤ) + u) *
            ((p : ℝ) ^ u.natAbs * b ^ k) := by
          rw [h1e_zpow]
          exact mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpi_pow π) hCcomb_pos.le) (zpow_nonneg h1e_pos.le _))
            hrate (by positivity) (by positivity)
      _ = _ := by ring
  calc ∑ m : tupleClassC3 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k
      ≤ ∑ π : AddSubgroup M, (Nat.card {m : Fin n → M // inComb π m} : ℝ) * bound π := hsum_le
    _ ≤ ∑ _ : AddSubgroup M, Ccomb * (Nat.card M : ℝ) ^ u.natAbs * (p : ℝ) ^ u.natAbs *
          (1 + ε) ^ (2 * (n : ℤ) + u) * b ^ k := Finset.sum_le_sum fun π _ ↦ by
        by_cases hmod : isMod π
        · refine hcombine π one_pos hb_pos.le ?_ (by simp [bound, hmod]) ?_
          · rw [div_one]
            exact card_comb_le_of_stab_le hε T n π (by exact_mod_cast card_stab_le_card h1 π)
          · simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hp_ge1) (pow_nonneg hb_pos.le k)
        · have hnot_smul : ¬ ∀ (r : R) (x : M), x ∈ π → r • x ∈ π := fun hsmul ↦ hmod
            ⟨{ carrier := π, add_mem' := π.add_mem, zero_mem' := π.zero_mem,
               smul_mem' := fun r _ hx ↦ hsmul r _ hx }, rfl⟩
          exact hcombine π hp_pos hα_nn (card_comb_le_of_stab_le hε T n π ((le_div_iff₀ hp_pos).mpr
              (by exact_mod_cast card_stabilizer_mul_char_le h1 hgen hnot_smul)))
            (by simp [bound, hmod])
            (((mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hp_pos.le) hp_inv_le_b n)
                (pow_le_one₀ hα_nn (by linarith [minNonzeroModProb_pos R M μ]))
                (pow_nonneg hα_nn k) (pow_nonneg hb_pos.le n)).trans_eq (mul_one _)).trans hbn_le)
    _ = C * (1 + ε) ^ (2 * (n : ℤ) + u) * b ^ k := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
        simp only [C]; ring

end CombinatorialAndMainC3

end Papers.arxiv_2601_10821
