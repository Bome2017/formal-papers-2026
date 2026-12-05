module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel de Carvalho, "On the Kolmogorov
   Superposition Theorem and Regular Means", arXiv:2601.09659, https://arxiv.org/abs/2601.09659.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuasiArithmeticMean.Interval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Convex.FiniteMean

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Regular Means and Kolmogorov's Axiomatic Framework

This module formalizes the axiomatic framework for regular (quasi-arithmetic) means from
Section 1.2 of Miguel de Carvalho, *On the Kolmogorov Superposition Theorem and
Regular Means* (`arXiv:2601.09659`).

## Main declarations

* `Papers.arxiv_2601_09659.IsRegularMeanAxioms`: Kolmogorov's four axioms (A1–A4) for a family of
  mean functions `M n : (Fin n → ℝ) → ℝ` on an interval `Ω ⊆ ℝ` (coordinatewise continuity and
  strict monotonicity, permutation symmetry, idempotence, and associativity/decomposability).
* `Papers.arxiv_2601_09659.IsRegularGenerator`: continuous strictly monotone generator
  functions `g : ℝ → ℝ` on a nonempty interval `Ω ⊆ ℝ`.
* `Papers.arxiv_2601_09659.regularMean` and
  `Papers.arxiv_2601_09659.regularMean_eq_quasiArithmeticMeanOn`: the quasi-arithmetic mean
  `M_g(x) = g⁻¹(n⁻¹ ∑ᵢ g(xᵢ))` defined via `Real.invOnSet` and `TauCeti.finiteMean`, and its
  bridge to `MeasureTheory.quasiArithmeticMeanOn`.
* `Papers.arxiv_2601_09659.isRegularMeanAxioms_regularMean`: every regular generator on a
  nonempty interval defines a regular mean satisfying axioms A1–A4.
* `Papers.arxiv_2601_09659.regularMean_id_eq`, `Papers.arxiv_2601_09659.regularMean_log_eq`,
  `Papers.arxiv_2601_09659.regularMean_inv_eq`, `Papers.arxiv_2601_09659.regularMean_rpow_eq`,
  `Papers.arxiv_2601_09659.regularMean_exp_eq`: exact specializations to the arithmetic,
  geometric, harmonic, power, and exponential means in Section 1.2 and Table 1.

## Source correspondence

* Section 1.2, axioms A1–A4: `IsRegularMeanAxioms`.
* Section 1.2, Equation: `regularMean`, `regularMean_eq_quasiArithmeticMeanOn`,
  `isRegularMeanAxioms_regularMean`.
* Section 1.2 & Section 2.2 Table 1: `regularMean_id_eq`,
  `regularMean_log_eq`, `regularMean_inv_eq`, `regularMean_rpow_eq`, `regularMean_exp_eq`.

## Formalization notes

None in Section 1.2. (See `Papers/arxiv_2601_09659/README.md` `## Refuted Key Results` and
`## Formalization Notes` for source discrepancies in Sections 2.1, 2.3, 3.1–3.2, and 4.1–4.3.)
-/

public section

namespace Papers.arxiv_2601_09659

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### 1. Kolmogorov's Axioms A1–A4 for Regular Means -/

/-- The coordinatewise domain `{x : Fin n → ℝ | ∀ i, x i ∈ Ω}` for `n`-tuples in `Ω ⊆ ℝ`. -/
@[expose] def tupleDomain (Ω : Set ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i, x i ∈ Ω}

@[simp]
theorem mem_tupleDomain_iff {Ω : Set ℝ} {n : ℕ} {x : Fin n → ℝ} :
    x ∈ tupleDomain Ω n ↔ ∀ i, x i ∈ Ω :=
  Iff.rfl

/-- Prefix-replacement tuple `(m, ..., m, x_{n₀}, ..., x_{n-1})` used in Axiom A4, replacing the
first `n₀` entries of `x : Fin n → ℝ` by `m`. -/
@[expose] def replacePrefix {n : ℕ} (n₀ : ℕ) (m : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i.1 < n₀ then m else x i

theorem replacePrefix_apply {n : ℕ} (n₀ : ℕ) (m : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    replacePrefix n₀ m x i = if i.1 < n₀ then m else x i :=
  rfl

/-- Restriction of `x : Fin n → ℝ` to its first `n₀` coordinates when `n₀ ≤ n`. -/
@[expose] def takePrefix {n n₀ : ℕ} (hn₀ : n₀ ≤ n) (x : Fin n → ℝ) : Fin n₀ → ℝ :=
  fun j ↦ x ⟨j.1, Nat.lt_of_lt_of_le j.2 hn₀⟩

theorem takePrefix_apply {n n₀ : ℕ} (hn₀ : n₀ ≤ n) (x : Fin n → ℝ) (j : Fin n₀) :
    takePrefix hn₀ x j = x ⟨j.1, Nat.lt_of_lt_of_le j.2 hn₀⟩ :=
  rfl

/-- Kolmogorov's four axioms (A1–A4) for a family of regular means `M n : (Fin n → ℝ) → ℝ` on an
interval `Ω ⊆ ℝ`:
1. `A1`: for every `n`, `M n` is continuous on `tupleDomain Ω n` and strictly increasing in each
   coordinate on `tupleDomain Ω n`;
2. `A2`: for every `n`, `M n` is symmetric under all permutations of `Fin n`;
3. `A3`: `M n (fun _ ↦ x) = x` for all `n ≥ 1` and `x ∈ Ω`;
4. `A4`: for all `n ≥ 1`, `1 ≤ n₀ ≤ n`, and `x ∈ tupleDomain Ω n`, replacing the first `n₀`
   coordinates by their mean `m = M n₀ (takePrefix hn₀ x)` leaves `M n x` unchanged. -/
structure IsRegularMeanAxioms (Ω : Set ℝ) (M : ∀ n : ℕ, (Fin n → ℝ) → ℝ) : Prop where
  /-- A1 (continuity): `M n` is continuous on `Ω^n`. -/
  continuousOn : ∀ n : ℕ, ContinuousOn (M n) (tupleDomain Ω n)
  /-- A1 (strict monotonicity): `M n` is strictly increasing in each coordinate on `Ω^n`. -/
  strictMono_coord : ∀ (n : ℕ) {x y : Fin n → ℝ},
    x ∈ tupleDomain Ω n → y ∈ tupleDomain Ω n →
    (∀ i, x i ≤ y i) → (∃ i, x i < y i) → M n x < M n y
  /-- A2 (symmetry): `M n` is invariant under coordinate permutations. -/
  symmetric : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) {x : Fin n → ℝ},
    x ∈ tupleDomain Ω n → M n (x ∘ σ) = M n x
  /-- A3 (idempotence / reflexivity): the mean of identical values equals their common value. -/
  idempotent : ∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, x ∈ Ω → M n (fun _ ↦ x) = x
  /-- A4 (associativity / decomposability): replacing the first `n₀` entries by their mean
  preserves the overall mean. -/
  associative : ∀ {n n₀ : ℕ}, 1 ≤ n₀ → ∀ (hn₀ : n₀ ≤ n) {x : Fin n → ℝ},
    x ∈ tupleDomain Ω n →
    M n (replacePrefix n₀ (M n₀ (takePrefix hn₀ x)) x) = M n x

/-! ### 2. Regular Generators and Quasi-Arithmetic Means -/

/-- A continuous strictly monotone generator `g : ℝ → ℝ` on a nonempty interval `Ω ⊆ ℝ`. -/
def IsRegularGenerator (Ω : Set ℝ) (g : ℝ → ℝ) : Prop :=
  Ω.OrdConnected ∧ Ω.Nonempty ∧ ContinuousOn g Ω ∧ (StrictMonoOn g Ω ∨ StrictAntiOn g Ω)

theorem IsRegularGenerator.mk' {Ω : Set ℝ} {g : ℝ → ℝ} (hord : Ω.OrdConnected)
    (hne : Ω.Nonempty) (hcont : ContinuousOn g Ω)
    (hmono : StrictMonoOn g Ω ∨ StrictAntiOn g Ω) : IsRegularGenerator Ω g :=
  ⟨hord, hne, hcont, hmono⟩

theorem IsRegularGenerator.ordConnected {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g) :
    Ω.OrdConnected := hg.1

theorem IsRegularGenerator.nonempty {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g) :
    Ω.Nonempty := hg.2.1

theorem IsRegularGenerator.continuousOn {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g) :
    ContinuousOn g Ω := hg.2.2.1

theorem IsRegularGenerator.strictMonoOrAnti {Ω : Set ℝ} {g : ℝ → ℝ}
    (hg : IsRegularGenerator Ω g) : StrictMonoOn g Ω ∨ StrictAntiOn g Ω := hg.2.2.2

theorem IsRegularGenerator.injOn {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g) :
    Set.InjOn g Ω := by
  rcases hg.strictMonoOrAnti with hmono | hanti
  · exact hmono.injOn
  · exact hanti.injOn

theorem IsRegularGenerator.ordConnected_image {Ω : Set ℝ} {g : ℝ → ℝ}
    (hg : IsRegularGenerator Ω g) : (g '' Ω).OrdConnected :=
  (hg.ordConnected.isPreconnected.image g hg.continuousOn).ordConnected

theorem IsRegularGenerator.neg {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g) :
    IsRegularGenerator Ω (fun t ↦ -g t) := by
  refine ⟨hg.ordConnected, hg.nonempty, hg.continuousOn.neg, ?_⟩
  rcases hg.strictMonoOrAnti with hmono | hanti
  · exact Or.inr hmono.neg
  · exact Or.inl hanti.neg

/-- The regular (quasi-arithmetic) mean `M_g(x) = g⁻¹(n⁻¹ ∑ᵢ g(xᵢ))` generated by `g` on `Ω`,
returning `0` when `n = 0`, using `Real.invOnSet` and `TauCeti.finiteMean`. -/
noncomputable def regularMean (Ω : Set ℝ) (g : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if 1 ≤ n then Real.invOnSet g Ω (TauCeti.finiteMean ℝ (fun i ↦ g (x i))) else 0

theorem regularMean_def (Ω : Set ℝ) (g : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) :
    regularMean Ω g n x =
      if 1 ≤ n then Real.invOnSet g Ω (TauCeti.finiteMean ℝ (fun i ↦ g (x i))) else 0 := by
  rw [regularMean]

@[simp]
theorem regularMean_zero (Ω : Set ℝ) (g : ℝ → ℝ) (x : Fin 0 → ℝ) :
    regularMean Ω g 0 x = 0 := by
  simp [regularMean_def]

/-- For `n ≥ 1`, `regularMean Ω g n x` coincides with `MeasureTheory.quasiArithmeticMeanOn`
with respect to counting measure on `Fin n`. -/
theorem regularMean_eq_quasiArithmeticMeanOn (Ω : Set ℝ) (g : ℝ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    regularMean Ω g n x = MeasureTheory.quasiArithmeticMeanOn g Ω x Measure.count := by
  rw [regularMean_def, ite_eq_left hn, MeasureTheory.quasiArithmeticMeanOn_def]
  have hcount_real : (Measure.count : Measure (Fin n)).real Set.univ = (n : ℝ) := by
    simp [Measure.real, Measure.count_univ]
  have hint_eq : ∫ i : Fin n, g (x i) ∂Measure.count = ∑ i : Fin n, g (x i) := by
    simp
  rw [hcount_real, hint_eq, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]

/-- For `n ≥ 1` and `x ∈ Ω^n`, the arithmetic mean `n⁻¹ ∑ᵢ g(xᵢ)` belongs to `g '' Ω`. -/
theorem finiteMean_image_mem {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ tupleDomain Ω n) :
    TauCeti.finiteMean ℝ (fun i ↦ g (x i)) ∈ g '' Ω := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  obtain ⟨i_min, _, hi_min⟩ :=
    Finset.exists_min_image Finset.univ (fun i ↦ g (x i)) Finset.univ_nonempty
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ g (x i)) Finset.univ_nonempty
  have hlo : g (x i_min) ≤ TauCeti.finiteMean ℝ (fun i ↦ g (x i)) := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    rw [inv_mul_eq_div, le_div_iff₀ hn_pos]
    calc
      g (x i_min) * (n : ℝ) = ∑ _i : Fin n, g (x i_min) := by
        simp [mul_comm]
      _ ≤ ∑ i : Fin n, g (x i) :=
        Finset.sum_le_sum fun i _ ↦ hi_min i (Finset.mem_univ i)
  have hhi : TauCeti.finiteMean ℝ (fun i ↦ g (x i)) ≤ g (x i_max) := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    rw [inv_mul_eq_div, div_le_iff₀ hn_pos]
    calc
      ∑ i : Fin n, g (x i) ≤ ∑ _i : Fin n, g (x i_max) :=
        Finset.sum_le_sum fun i _ ↦ hi_max i (Finset.mem_univ i)
      _ = g (x i_max) * (n : ℝ) := by simp [mul_comm]
  exact hg.ordConnected_image.out ⟨x i_min, hx i_min, rfl⟩ ⟨x i_max, hx i_max, rfl⟩ ⟨hlo, hhi⟩

theorem regularMean_mem {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ tupleDomain Ω n) :
    regularMean Ω g n x ∈ Ω := by
  rw [regularMean_def, ite_eq_left hn]
  exact Real.invOnSet_mem_of_mem_image (finiteMean_image_mem hg hn hx)

theorem apply_regularMean {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ tupleDomain Ω n) :
    g (regularMean Ω g n x) = TauCeti.finiteMean ℝ (fun i ↦ g (x i)) := by
  rw [regularMean_def, ite_eq_left hn]
  exact Real.apply_invOnSet_of_mem_image (finiteMean_image_mem hg hn hx)

theorem regularMean_eq_iff {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ tupleDomain Ω n)
    {m : ℝ} (hm : m ∈ Ω) :
    regularMean Ω g n x = m ↔ g m = TauCeti.finiteMean ℝ (fun i ↦ g (x i)) := by
  refine ⟨fun h ↦ h ▸ apply_regularMean hg hn hx, fun h ↦ ?_⟩
  exact hg.injOn (regularMean_mem hg hn hx) hm ((apply_regularMean hg hn hx).trans h.symm)

/-- Positive or negative affine rescaling `a * g + b` (`a ≠ 0`) preserves the regular mean. -/
theorem regularMean_affine_gen {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g)
    {a b : ℝ} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ tupleDomain Ω n) :
    regularMean Ω (fun t ↦ a * g t + b) n x = regularMean Ω g n x := by
  have haff : IsRegularGenerator Ω (fun t ↦ a * g t + b) := by
    refine ⟨hg.ordConnected, hg.nonempty,
      (continuousOn_const.mul hg.continuousOn).add continuousOn_const, ?_⟩
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · rcases hg.strictMonoOrAnti with hmono | hanti
      · exact Or.inr fun u hu v hv huv ↦ add_lt_add_left
          (mul_lt_mul_of_neg_left (hmono hu hv huv) ha_neg) b
      · exact Or.inl fun u hu v hv huv ↦ add_lt_add_left
          (mul_lt_mul_of_neg_left (hanti hu hv huv) ha_neg) b
    · rcases hg.strictMonoOrAnti with hmono | hanti
      · exact Or.inl fun u hu v hv huv ↦ add_lt_add_left
          (mul_lt_mul_of_pos_left (hmono hu hv huv) ha_pos) b
      · exact Or.inr fun u hu v hv huv ↦ add_lt_add_left
          (mul_lt_mul_of_pos_left (hanti hu hv huv) ha_pos) b
  rw [regularMean_eq_iff haff hn hx (regularMean_mem hg hn hx), apply_regularMean hg hn hx]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  simp only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn_pos.ne']

/-- Negating the generator leaves the regular mean unchanged (`M_{-g} = M_g`). -/
theorem regularMean_neg_gen {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g)
    (n : ℕ) {x : Fin n → ℝ} (hx : x ∈ tupleDomain Ω n) :
    regularMean Ω (fun t ↦ -g t) n x = regularMean Ω g n x := by
  by_cases hn : 1 ≤ n
  · have heq : (fun t ↦ -g t) = fun t ↦ (-1 : ℝ) * g t + 0 := by ext t; ring
    rw [heq]
    exact regularMean_affine_gen hg (by norm_num) hn hx
  · have h0 : n = 0 := Nat.eq_zero_of_not_pos (by omega)
    subst h0
    simp

/-! ### 3. Verification that `M_g` Satisfies Kolmogorov's Axioms A1–A4 -/

/-- Every regular generator `g` on a nonempty interval `Ω` produces a regular mean satisfying
Kolmogorov's axioms A1–A4 (`IsRegularMeanAxioms Ω (regularMean Ω g)`). -/
theorem isRegularMeanAxioms_regularMean {Ω : Set ℝ} {g : ℝ → ℝ}
    (hg : IsRegularGenerator Ω g) :
    IsRegularMeanAxioms Ω (regularMean Ω g) where
  continuousOn n := by
    by_cases hn : 1 ≤ n
    · have h_eq : Set.EqOn (regularMean Ω g n)
          (fun x ↦ Real.invOnSet g Ω (TauCeti.finiteMean ℝ (fun i ↦ g (x i))))
          (tupleDomain Ω n) := by
        intro x _
        rw [regularMean_def, ite_eq_left hn]
      refine ContinuousOn.congr ?_ h_eq
      refine (Real.continuousOn_invOnSet hg.ordConnected.convex
        hg.continuousOn hg.strictMonoOrAnti).comp ?_ (fun x hx ↦ finiteMean_image_mem hg hn hx)
      rw [continuousOn_iff_continuous_domRestrict]
      have hcoord (i : Fin n) : Continuous (fun x : tupleDomain Ω n ↦ g (x.1 i)) :=
        hg.continuousOn.comp_continuous ((continuous_apply i).comp continuous_subtype_val)
          (fun x ↦ x.2 i)
      have hsum_fin : Continuous (fun x : tupleDomain Ω n ↦ ∑ i : Fin n, g (x.1 i)) := by
        have h := Finset.sum_induction (s := Finset.univ)
          (fun i ↦ fun x : tupleDomain Ω n ↦ g (x.1 i))
          (fun f ↦ Continuous f) (fun _ _ hf₁ hf₂ ↦ hf₁.add hf₂) continuous_const
          (fun i _ ↦ hcoord i)
        convert h using 1
        ext x
        simp [Finset.sum_apply]
      have hsum : Continuous (fun x : tupleDomain Ω n ↦
          ((Fintype.card (Fin n) : ℝ)⁻¹ : ℝ) * ∑ i : Fin n, g (x.1 i)) :=
        continuous_const.mul hsum_fin
      convert hsum using 1
      ext x
      simp [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
    · have h0 : n = 0 := Nat.eq_zero_of_not_pos (by omega)
      subst h0
      exact continuousOn_const
  strictMono_coord n {x y} hx hy hle hlt := by
    rcases hlt with ⟨i₀, hi₀⟩
    have hn : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos i₀)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    rcases hg.strictMonoOrAnti with hmono | hanti
    · have hsum_lt : ∑ i : Fin n, g (x i) < ∑ i : Fin n, g (y i) :=
        Finset.sum_lt_sum (fun i _ ↦ hmono.monotoneOn (hx i) (hy i) (hle i))
          ⟨i₀, Finset.mem_univ i₀, hmono (hx i₀) (hy i₀) hi₀⟩
      have hmean_lt : TauCeti.finiteMean ℝ (fun i ↦ g (x i)) <
          TauCeti.finiteMean ℝ (fun i ↦ g (y i)) := by
        simp only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
        exact mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hn_pos)
      rw [regularMean_def, ite_eq_left hn, regularMean_def, ite_eq_left hn]
      exact Real.strictMonoOn_invOnSet hmono (finiteMean_image_mem hg hn hx)
        (finiteMean_image_mem hg hn hy) hmean_lt
    · have hsum_lt : ∑ i : Fin n, g (y i) < ∑ i : Fin n, g (x i) :=
        Finset.sum_lt_sum (fun i _ ↦ hanti.antitoneOn (hx i) (hy i) (hle i))
          ⟨i₀, Finset.mem_univ i₀, hanti (hx i₀) (hy i₀) hi₀⟩
      have hmean_lt : TauCeti.finiteMean ℝ (fun i ↦ g (y i)) <
          TauCeti.finiteMean ℝ (fun i ↦ g (x i)) := by
        simp only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
        exact mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hn_pos)
      rw [regularMean_def, ite_eq_left hn, regularMean_def, ite_eq_left hn]
      exact Real.strictAntiOn_invOnSet hanti (finiteMean_image_mem hg hn hy)
        (finiteMean_image_mem hg hn hx) hmean_lt
  symmetric n σ {x} _ := by
    rw [regularMean_def, regularMean_def]
    split_ifs with hn
    · have hsum : ∑ i : Fin n, g (x (σ i)) = ∑ i : Fin n, g (x i) :=
        Equiv.sum_comp σ (fun i ↦ g (x i))
      simp [TauCeti.finiteMean_eq_inv_smul_sum, hsum]
    · rfl
  idempotent {n} hn {c} hc := by
    rw [regularMean_eq_iff hg hn (fun _ ↦ hc) hc]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    simp [TauCeti.finiteMean_eq_inv_smul_sum, hn_pos.ne']
  associative {n n₀} hn₀ hle {x} hx := by
    have hn : 1 ≤ n := hn₀.trans hle
    have htake : takePrefix hle x ∈ tupleDomain Ω n₀ :=
      fun j ↦ hx ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩
    set m := regularMean Ω g n₀ (takePrefix hle x)
    have hm_mem : m ∈ Ω := regularMean_mem hg hn₀ htake
    have hgm : g m = TauCeti.finiteMean ℝ (fun j ↦ g (takePrefix hle x j)) :=
      apply_regularMean hg hn₀ htake
    have hrep_mem : replacePrefix n₀ m x ∈ tupleDomain Ω n := by
      intro i
      dsimp [replacePrefix]
      split_ifs
      · exact hm_mem
      · exact hx i
    rw [regularMean_eq_iff hg hn hrep_mem (regularMean_mem hg hn hx), apply_regularMean hg hn hx]
    have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn₀)
    have hsum_prefix : ∑ j : Fin n₀, g (x ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩) =
        (n₀ : ℝ) * g m := by
      rw [hgm, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul,
        mul_inv_cancel_left₀ hn₀_pos.ne']
      rfl
    have hsum_split : ∀ y : Fin n → ℝ,
        ∑ i : Fin n, g (y i) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n₀), g (y i)) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < n₀), g (y i)) :=
      fun y ↦ (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < n₀)
        (fun i ↦ g (y i))).symm
    let emb : Fin n₀ → Fin n := fun j ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩
    have hemb_inj : Function.Injective emb := fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)
    have hfilt_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n₀), g (x i) =
        ∑ j : Fin n₀, g (x (emb j)) := by
      symm
      refine Finset.sum_nbij emb
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h ↦ hemb_inj h)
        (fun i hi ↦ ?_)
        (fun _ _ ↦ rfl)
      have hi_lt : i.1 < n₀ := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.1, hi_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hcard : (Finset.univ.filter (fun i : Fin n ↦ i.1 < n₀)).card = n₀ := by
      have hcard_eq : (Finset.univ : Finset (Fin n₀)).card =
          (Finset.univ.filter (fun i : Fin n ↦ i.1 < n₀)).card := by
        refine Finset.card_nbij emb
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h ↦ hemb_inj h)
          (fun i hi ↦ ?_)
        have hi_lt : i.1 < n₀ := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.1, hi_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [← hcard_eq, Finset.card_fin]
    have hfilt_rep : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n₀),
        g (replacePrefix n₀ m x i) = (n₀ : ℝ) * g m := by
      calc
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n₀), g (replacePrefix n₀ m x i)
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n₀), g m := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [replacePrefix, (Finset.mem_filter.mp hi).2]
        _ = (n₀ : ℝ) * g m := by simp [hcard]
    have hfilt_tail : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < n₀),
        g (replacePrefix n₀ m x i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < n₀), g (x i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [replacePrefix, (Finset.mem_filter.mp hi).2]
    simp only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
    congr 1
    rw [hsum_split (replacePrefix n₀ m x), hsum_split x, hfilt_rep, hfilt_tail, hfilt_eq,
      hsum_prefix]

/-! ### 4. Classical Particular Cases (Section 1.2 and Table 1) -/

/-- The identity function `id` is a regular generator on `ℝ`. -/
theorem isRegularGenerator_id : IsRegularGenerator Set.univ (id : ℝ → ℝ) :=
  ⟨Set.ordConnected_univ, Set.univ_nonempty, continuous_id.continuousOn,
    Or.inl (strictMono_id.strictMonoOn _)⟩

/-- **Arithmetic mean** (`g(x) = x`, `Ω = ℝ`): `M_id(x) = n⁻¹ ∑ᵢ xᵢ`. -/
theorem regularMean_id_eq {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    regularMean Set.univ (id : ℝ → ℝ) n x = TauCeti.finiteMean ℝ x := by
  rw [regularMean_eq_iff isRegularGenerator_id hn (fun _ ↦ Set.mem_univ _) (Set.mem_univ _)]
  rfl

/-- `Real.log` is a regular generator on `(0, ∞)`. -/
theorem isRegularGenerator_log : IsRegularGenerator (Set.Ioi (0 : ℝ)) Real.log :=
  ⟨Set.ordConnected_Ioi, ⟨1, zero_lt_one⟩, Real.continuousOn_log.mono (fun _ hx ↦ hx.ne'),
    Or.inl Real.strictMonoOn_log⟩

/-- **Geometric mean** (`g(x) = log x`, `Ω = (0, ∞)`): `M_log(x) = (∏ᵢ xᵢ)^{1/n}`. -/
theorem regularMean_log_eq {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    regularMean (Set.Ioi (0 : ℝ)) Real.log n x =
      (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹) := by
  have hprod_pos : 0 < ∏ i : Fin n, x i := Finset.prod_pos fun i _ ↦ hx i
  have hrhs_pos : 0 < (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos hprod_pos _
  rw [regularMean_eq_iff isRegularGenerator_log hn hx hrhs_pos,
    Real.log_rpow hprod_pos, Real.log_prod (fun i _ ↦ (hx i).ne'),
    TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]

/-- `Inv.inv` (`x ↦ 1 / x`) is a regular generator on `(0, ∞)`. -/
theorem isRegularGenerator_inv : IsRegularGenerator (Set.Ioi (0 : ℝ)) (Inv.inv : ℝ → ℝ) :=
  ⟨Set.ordConnected_Ioi, ⟨1, zero_lt_one⟩,
    continuousOn_inv₀.mono (fun _ hx ↦ hx.ne'),
    Or.inr fun _ ha _ _ hab ↦ inv_strictAnti₀ ha hab⟩

/-- **Harmonic mean** (`g(x) = 1 / x`, `Ω = (0, ∞)`): `M_{1/x}(x) = n / ∑ᵢ xᵢ⁻¹`. -/
theorem regularMean_inv_eq {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    regularMean (Set.Ioi (0 : ℝ)) (Inv.inv : ℝ → ℝ) n x =
      (n : ℝ) / ∑ i : Fin n, (x i)⁻¹ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsum_pos : 0 < ∑ i : Fin n, (x i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hx i)) Finset.univ_nonempty
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hrhs_pos : 0 < (n : ℝ) / ∑ i : Fin n, (x i)⁻¹ := div_pos hn_pos hsum_pos
  rw [regularMean_eq_iff isRegularGenerator_inv hn hx hrhs_pos,
    TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, inv_div, div_eq_inv_mul]

/-- Power function `t ↦ t ^ p` (`p ≠ 0`) is a regular generator on `(0, ∞)`. -/
theorem isRegularGenerator_rpow {p : ℝ} (hp : p ≠ 0) :
    IsRegularGenerator (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := by
  refine ⟨Set.ordConnected_Ioi, ⟨1, zero_lt_one⟩,
    fun t ht ↦ (Real.continuousAt_rpow_const t p (Or.inl ht.ne')).continuousWithinAt, ?_⟩
  rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
  · exact Or.inr fun _ ha _ hb hab ↦ Real.rpow_lt_rpow_of_neg ha hab hp_neg
  · exact Or.inl fun _ ha _ hb hab ↦ Real.rpow_lt_rpow ha.le hab hp_pos

/-- **Power mean** (`g(x) = x^p`, `p ≠ 0`, `Ω = (0, ∞)`): `M_{x^p}(x) = (n⁻¹ ∑ᵢ xᵢ^p)^{1/p}`. -/
theorem regularMean_rpow_eq {p : ℝ} (hp : p ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    regularMean (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ p) n x =
      (TauCeti.finiteMean ℝ (fun i ↦ (x i) ^ p)) ^ p⁻¹ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmean_pos : 0 < TauCeti.finiteMean ℝ (fun i ↦ (x i) ^ p) := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hn_pos)
      (Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hx i) p) Finset.univ_nonempty)
  have hrhs_pos : 0 < (TauCeti.finiteMean ℝ (fun i ↦ (x i) ^ p)) ^ p⁻¹ :=
    Real.rpow_pos_of_pos hmean_pos _
  rw [regularMean_eq_iff (isRegularGenerator_rpow hp) hn hx hrhs_pos,
    ← Real.rpow_mul hmean_pos.le, inv_mul_cancel₀ hp, Real.rpow_one]

/-- `Real.exp` is a regular generator on `ℝ`. -/
theorem isRegularGenerator_exp : IsRegularGenerator Set.univ Real.exp :=
  ⟨Set.ordConnected_univ, Set.univ_nonempty, Real.continuous_exp.continuousOn,
    Or.inl (Real.exp_strictMono.strictMonoOn _)⟩

/-- **Exponential mean** (`g(x) = exp x`, `Ω = ℝ`): `M_exp(x) = log(n⁻¹ ∑ᵢ exp(xᵢ))`. -/
theorem regularMean_exp_eq {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    regularMean Set.univ Real.exp n x =
      Real.log (TauCeti.finiteMean ℝ (fun i ↦ Real.exp (x i))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmean_pos : 0 < TauCeti.finiteMean ℝ (fun i ↦ Real.exp (x i)) := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hn_pos)
      (Finset.sum_pos (fun i _ ↦ Real.exp_pos (x i)) Finset.univ_nonempty)
  rw [regularMean_eq_iff isRegularGenerator_exp hn (fun _ ↦ Set.mem_univ _) (Set.mem_univ _),
    Real.exp_log hmean_pos]

end Papers.arxiv_2601_09659
