module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abigail Langbridge, Martin Corless, Robert
   Shorten, "Sinkhorn-Knopp balancing with generalised martingale-type constraints",
   arXiv:2606.26739, https://arxiv.org/abs/2606.26739. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26739.GeneralAlgorithms

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Selectively-Relaxed Marginal OT: Optimiser Characterization and Algorithms 3 & 4

Formalization of the interior optimiser characterization (Lemma 2b `\label{lem:lem2b}` and its
boundary remark), the single-constraint step specializations of Algorithm 1 (Subsection 5.2
`\label{sec:3from1}`, Eqs. `(38)`--`(45)`), **Algorithm 3** (Eq. `(31)`), and the
Sinkhorn-Knopp-type dual scaling **Algorithm 4** (Eqs. `(32)`--`(37)`), together with their
equivalence and convergence to the unique minimizer of `\eqref{eq:GenOpt}`, and their bridge to
`TauCeti`'s `Matrix.IsDiagonalScaling`.

## Main declarations

- `isMinOn_relaxedMarginalsObj_iff_exists_scaling`: Lemma 2b, characterizing
  interior minimizers `T^*` of `relaxedMarginalsObj` in diagonal scaling form
  `T^*_{ij} = d_{1i} d_{2j} K_{ij}` on `Z` with fixed-point equations
  `\eqref{eq:d1i}`--`\eqref{eq:d2j2}`.
- `isDiagonalScaling_of_univ_scaling`: bridge from the Lemma 2b scaling form on `Z = Finset.univ`
  to `Matrix.IsDiagonalScaling K T^*`.
- `relaxedMarginals_boundary_zero_of_isMinOn`: Remark after Lemma 2b: if a minimizer vanishes at
  `(i, j) ∈ Z`, then every feasible plan in `RelaxedMarginalsFeasibleSet` vanishes at `(i, j)`.
- `alg3RowMult`, `alg3ColMult`, `alg3Seq`: **Algorithm 3** (`\eqref{eq:c_1Iterate}`--Eq. `(31)`).
- `alg1_hardRow_step`, `alg1_softRow_step`, `alg1_hardCol_step`, `alg1_softCol_step`,
  `alg3Seq_eq_alg5Seq_cycle`: Subsection 5.2, showing each step of
  Algorithm 1 specializes to the row/column multipliers and one outer iteration of Algorithm 3
  equals one full cycle of `|ι| + |κ|` coordinate-scaling steps.
- `tendsto_alg3Seq_and_isMinOn`: convergence of Algorithm 3 to the unique minimizer of
  `\eqref{eq:GenOpt}`.
- `alg4RowDualSeq`, `alg4ColDualSeq`, `alg4PlanSeq`, `alg4PlanSeq_isDiagonalScaling`,
  `alg4PlanSeq_eq_alg3Seq`, `tendsto_alg4PlanSeq_and_isMinOn`: **Algorithm 4**
  (Eqs. `(32)`--`(37)`), its equivalence with Algorithm 3, and its convergence.

## Source correspondence

- `arxiv.tex` (`arXiv:2606.26739`): Section 2.4.1, Section 3 (Algorithms 3 and 4, Eqs.
  `(31)`--`(37)`), Section 4.2
  (`\label{lem:lem2b}` and Remark), and Section 5.2.
-/

@[expose] public section

open Filter Finset Matrix Optimization Real Set

namespace Papers.arxiv_2606_26739

/-! ### Auxiliary `rpow` algebraic identities for relaxed marginals -/

section RpowIdentities

/-- Solves `d * s = d ^ (-1 / γ) * u` for `d > 0` when `s > 0` and `γ > 0`. -/
lemma rpow_eq_div_rpow_of_pos {d u s γ : ℝ} (hd : 0 < d) (hs : 0 < s)
    (hγ : 0 < γ) (heq : d * s = d ^ (-1 / γ) * u) :
    d = (u / s) ^ (γ / (1 + γ)) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hexp1 : 1 + 1 / γ = (1 + γ) / γ := by field_simp; ring
  have hpow : d ^ ((1 + γ) / γ) = u / s := by
    rw [← hexp1, Real.rpow_add hd, Real.rpow_one]
    have hmul : d * d ^ (1 / γ) * s = u := by
      have hzero : -1 / γ + 1 / γ = 0 := by ring
      calc d * d ^ (1 / γ) * s
          = (d * s) * d ^ (1 / γ) := by ring
        _ = (d ^ (-1 / γ) * u) * d ^ (1 / γ) := by rw [heq]
        _ = (d ^ (-1 / γ) * d ^ (1 / γ)) * u := by ring
        _ = d ^ (-1 / γ + 1 / γ) * u := by rw [← Real.rpow_add hd]
        _ = u := by rw [hzero, Real.rpow_zero, one_mul]
    exact (eq_div_iff hs.ne').mpr hmul
  calc d = d ^ (((1 + γ) / γ) * (γ / (1 + γ))) := by
        have hmul1 : ((1 + γ) / γ) * (γ / (1 + γ)) = 1 := by field_simp
        rw [hmul1, Real.rpow_one]
    _ = (d ^ ((1 + γ) / γ)) ^ (γ / (1 + γ)) := Real.rpow_mul hd.le _ _
    _ = (u / s) ^ (γ / (1 + γ)) := by rw [hpow]

/-- Converse to `rpow_eq_div_rpow_of_pos`: `d = (u / s) ^ (γ / (1 + γ))` satisfies
`d * s = d ^ (-1 / γ) * u`. -/
lemma eq_of_rpow_eq_div_rpow {d u s γ : ℝ} (hd : 0 < d) (hu : 0 < u) (hs : 0 < s)
    (hγ : 0 < γ) (heq : d = (u / s) ^ (γ / (1 + γ))) :
    d * s = d ^ (-1 / γ) * u := by
  have h1γ : 0 < 1 + γ := by linarith
  have hus : 0 < u / s := div_pos hu hs
  have hpow : d ^ ((1 + γ) / γ) = u / s := by
    rw [heq, ← Real.rpow_mul hus.le]
    have hmul1 : (γ / (1 + γ)) * ((1 + γ) / γ) = 1 := by field_simp
    rw [hmul1, Real.rpow_one]
  have hexp1 : 1 + 1 / γ = (1 + γ) / γ := by field_simp; ring
  rw [← hexp1, Real.rpow_add hd, Real.rpow_one] at hpow
  have hmul : d * d ^ (1 / γ) * s = u := (eq_div_iff hs.ne').mp hpow
  have hzero : 1 / γ + -1 / γ = 0 := by ring
  calc d * s = (d * d ^ (1 / γ) * s) * d ^ (-1 / γ) := by
        calc d * s = d * s * d ^ (1 / γ + -1 / γ) := by rw [hzero, Real.rpow_zero, mul_one]
          _ = d * s * (d ^ (1 / γ) * d ^ (-1 / γ)) := by rw [Real.rpow_add hd]
          _ = (d * d ^ (1 / γ) * s) * d ^ (-1 / γ) := by ring
    _ = u * d ^ (-1 / γ) := by rw [hmul]
    _ = d ^ (-1 / γ) * u := by ring

end RpowIdentities

/-! ### Lemma 2b, boundary remark, and `Matrix.IsDiagonalScaling` bridge -/

section Lemma2b

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Embeds a plan `T` and relaxed marginal vectors `(u, v)` into `Z ⊕ (ι \ I) ⊕ (κ \ J) → ℝ`. -/
noncomputable def margEmbed (Z : Finset (ι × κ)) (I : Finset ι) (J : Finset κ)
    (T : Matrix ι κ ℝ) (u : {i : ι // i ∉ I} → ℝ) (v : {j : κ // j ∉ J} → ℝ) :
    {p // p ∈ Z} ⊕ {i : ι // i ∉ I} ⊕ {j : κ // j ∉ J} → ℝ :=
  Sum.elim (fun p : Z ↦ T p.1.1 p.1.2) (Sum.elim u v)

/-- Linear constraint rows `A` for the relaxed-marginals system on `Z ⊕ (ι \ I) ⊕ (κ \ J)`. -/
noncomputable def margA (Z : Finset (ι × κ)) (I : Finset ι) (J : Finset κ)
    (l : ι ⊕ κ) : {p // p ∈ Z} ⊕ {i : ι // i ∉ I} ⊕ {j : κ // j ∉ J} → ℝ :=
  match l with
  | Sum.inl i =>
    Sum.elim (fun p : Z ↦ if p.1.1 = i then 1 else 0)
      (Sum.elim (fun i' : {i' : ι // i' ∉ I} ↦ if i'.1 = i then -1 else 0) (fun _ ↦ 0))
  | Sum.inr j =>
    Sum.elim (fun p : Z ↦ if p.1.2 = j then 1 else 0)
      (Sum.elim (fun _ ↦ 0) (fun j' : {j' : κ // j' ∉ J} ↦ if j'.1 = j then -1 else 0))

/-- Right-hand side vector `\tilde{b}` for the extended relaxed-marginals linear system. -/
def margB (utilde : ι → ℝ) (vtilde : κ → ℝ) (I : Finset ι) (J : Finset κ)
    (l : ι ⊕ κ) : ℝ :=
  match l with
  | Sum.inl i => if i ∈ I then utilde i else 0
  | Sum.inr j => if j ∈ J then vtilde j else 0

/-- KL weight vector `\gamma` on `Z ⊕ (ι \ I) ⊕ (κ \ J)` (`1` on `Z`, `\gamma_1` on `ι \ I`,
`\gamma_2` on `κ \ J`). -/
noncomputable def margGamma (Z : Finset (ι × κ)) (I : Finset ι) (J : Finset κ)
    (γ₁ : ι → ℝ) (γ₂ : κ → ℝ) :
    {p // p ∈ Z} ⊕ {i : ι // i ∉ I} ⊕ {j : κ // j ∉ J} → ℝ :=
  Sum.elim (fun _ : Z ↦ 1)
    (Sum.elim (fun i : {i : ι // i ∉ I} ↦ γ₁ i.1) (fun j : {j : κ // j ∉ J} ↦ γ₂ j.1))

/-- Evaluates the inner product `⟨margA Z I J l, margEmbed Z I J T u v⟩`. -/
lemma marg_sum_formula (Z : Finset (ι × κ)) (I : Finset ι) (J : Finset κ)
    (T : Matrix ι κ ℝ) (u : {i : ι // i ∉ I} → ℝ) (v : {j : κ // j ∉ J} → ℝ) (l : ι ⊕ κ) :
    (∑ w, margA Z I J l w * margEmbed Z I J T u v w) =
      match l with
      | Sum.inl i =>
        (∑ p ∈ Z with p.1 = i, T p.1 p.2) - if hi : i ∉ I then u ⟨i, hi⟩ else 0
      | Sum.inr j =>
        (∑ p ∈ Z with p.2 = j, T p.1 p.2) - if hj : j ∉ J then v ⟨j, hj⟩ else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases l with i | j
  · have hZ : ∑ p : Z,
        margA Z I J (Sum.inl i) (Sum.inl p) * margEmbed Z I J T u v (Sum.inl p) =
        ∑ p ∈ Z with p.1 = i, T p.1 p.2 := by
      rw [Finset.sum_filter, ← Finset.sum_coe_sort Z (fun p ↦ if p.1 = i then T p.1 p.2 else 0)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [margA, margEmbed, Sum.elim_inl]
      split_ifs <;> ring
    have hu : ∑ i' : {i' : ι // i' ∉ I},
        margA Z I J (Sum.inl i) (Sum.inr (Sum.inl i')) *
          margEmbed Z I J T u v (Sum.inr (Sum.inl i')) =
        -(if hi : i ∉ I then u ⟨i, hi⟩ else 0) := by
      by_cases hi : i ∉ I
      · simp only [dite_eq_left hi]
        have hsplit : ∀ i' ∈ (Finset.univ : Finset {i' : ι // i' ∉ I}),
            margA Z I J (Sum.inl i) (Sum.inr (Sum.inl i')) *
              margEmbed Z I J T u v (Sum.inr (Sum.inl i')) =
            if i' = ⟨i, hi⟩ then -u ⟨i, hi⟩ else 0 := by
          intro i' _
          by_cases heq : i' = ⟨i, hi⟩
          · subst heq; simp [margA, margEmbed]
          · have hne : i'.1 ≠ i := fun h ↦ heq (Subtype.ext h)
            simp [margA, heq, hne]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq']
        simp
      · simp only [dite_eq_right hi, neg_zero]
        refine Finset.sum_eq_zero fun i' _ ↦ ?_
        have hne : i'.1 ≠ i := fun h ↦ hi (h ▸ i'.2)
        simp [margA, hne]
    have hv : ∑ j' : {j' : κ // j' ∉ J},
        margA Z I J (Sum.inl i) (Sum.inr (Sum.inr j')) *
          margEmbed Z I J T u v (Sum.inr (Sum.inr j')) = 0 := by
      simp [margA]
    rw [hZ, hu, hv]
    ring
  · have hZ : ∑ p : Z,
        margA Z I J (Sum.inr j) (Sum.inl p) * margEmbed Z I J T u v (Sum.inl p) =
        ∑ p ∈ Z with p.2 = j, T p.1 p.2 := by
      rw [Finset.sum_filter, ← Finset.sum_coe_sort Z (fun p ↦ if p.2 = j then T p.1 p.2 else 0)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [margA, margEmbed, Sum.elim_inl]
      split_ifs <;> ring
    have hu : ∑ i' : {i' : ι // i' ∉ I},
        margA Z I J (Sum.inr j) (Sum.inr (Sum.inl i')) *
          margEmbed Z I J T u v (Sum.inr (Sum.inl i')) = 0 := by
      simp [margA]
    have hv : ∑ j' : {j' : κ // j' ∉ J},
        margA Z I J (Sum.inr j) (Sum.inr (Sum.inr j')) *
          margEmbed Z I J T u v (Sum.inr (Sum.inr j')) =
        -(if hj : j ∉ J then v ⟨j, hj⟩ else 0) := by
      by_cases hj : j ∉ J
      · simp only [dite_eq_left hj]
        have hsplit : ∀ j' ∈ (Finset.univ : Finset {j' : κ // j' ∉ J}),
            margA Z I J (Sum.inr j) (Sum.inr (Sum.inr j')) *
              margEmbed Z I J T u v (Sum.inr (Sum.inr j')) =
            if j' = ⟨j, hj⟩ then -v ⟨j, hj⟩ else 0 := by
          intro j' _
          by_cases heq : j' = ⟨j, hj⟩
          · subst heq; simp [margA, margEmbed]
          · have hne : j'.1 ≠ j := fun h ↦ heq (Subtype.ext h)
            simp [margA, heq, hne]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq']
        simp
      · simp only [dite_eq_right hj, neg_zero]
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have hne : j'.1 ≠ j := fun h ↦ hj (h ▸ j'.2)
        simp [margA, hne]
    rw [hZ, hu, hv]
    ring
omit [Fintype ι] [DecidableEq κ] in
/-- Rewrites a row sum `∑ j, T i j` as a restricted sum over `Z` when `T` vanishes outside `Z`. -/
lemma row_sum_eq_filter_Z {Z : Finset (ι × κ)} {T : Matrix ι κ ℝ}
    (hT : ∀ i j, (i, j) ∉ Z → T i j = 0) (i : ι) :
    (∑ j : κ, T i j) = ∑ p ∈ Z with p.1 = i, T p.1 p.2 := by
  classical
  have h1 : (∑ j : κ, T i j) = ∑ j ∈ Finset.univ with (i, j) ∈ Z, T i j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (i, j) ∈ Z
    · simp [hj]
    · simp [hj, hT i j hj]
  rw [h1]
  refine Finset.sum_bij (fun (j : κ) _ ↦ (i, j)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.2, rfl⟩
  · intro j₁ _ j₂ _ h
    exact (Prod.mk.inj h).2
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rcases p with ⟨i', j'⟩; rcases hp with ⟨hpZ, rfl⟩; exact hpZ
    · rcases p with ⟨i', j'⟩; rcases hp with ⟨_, rfl⟩; rfl
  · intro j _
    rfl
omit [Fintype κ] [DecidableEq ι] in
/-- Rewrites a column sum `∑ i, T i j` as a sum over `Z` when `T` vanishes outside `Z`. -/
lemma col_sum_eq_filter_Z {Z : Finset (ι × κ)} {T : Matrix ι κ ℝ}
    (hT : ∀ i j, (i, j) ∉ Z → T i j = 0) (j : κ) :
    (∑ i : ι, T i j) = ∑ p ∈ Z with p.2 = j, T p.1 p.2 := by
  classical
  have h1 : (∑ i : ι, T i j) = ∑ i ∈ Finset.univ with (i, j) ∈ Z, T i j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i, j) ∈ Z
    · simp [hi]
    · simp [hi, hT i j hi]
  rw [h1]
  refine Finset.sum_bij (fun (i : ι) _ ↦ (i, j)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.2, rfl⟩
  · intro i₁ _ i₂ _ h
    exact (Prod.mk.inj h).1
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rcases p with ⟨i', j'⟩; rcases hp with ⟨hpZ, rfl⟩; exact hpZ
    · rcases p with ⟨i', j'⟩; rcases hp with ⟨_, rfl⟩; rfl
  · intro i _
    rfl

/-- **Lemma 2b** in `arxiv.tex`:
suppose `K_{ij} > 0` on `Z` (and `0` outside `Z`), `\tilde{u}_i, \tilde{v}_j > 0`,
`\gamma_{1i}, \gamma_{2j} > 0`, every row and column has at least one allowed pair in `Z`, and
every `(i, j) ∈ Z` is strictly positive on some feasible plan in `RelaxedMarginalsFeasibleSet`.
Then `T^* ∈ AllowablePlans Z` is an optimal plan for `\eqref{eq:GenOpt}` if and only if there
exist positive scaling vectors `d_1 : ι → ℝ`, `d_2 : κ → ℝ` such that
`T^*_{ij} = d_{1i} d_{2j} K_{ij}` for `(i, j) ∈ Z` and `d_1, d_2` satisfy the fixed-point
equations `\eqref{eq:d1i}`--`\eqref{eq:d2j2}`. -/
theorem isMinOn_relaxedMarginalsObj_iff_exists_scaling
    {Z : Finset (ι × κ)} {K : Matrix ι κ ℝ}
    (hK : ∀ p ∈ Z, 0 < K p.1 p.2) (hK_zero : ∀ i j, (i, j) ∉ Z → K i j = 0)
    {utilde : ι → ℝ} {vtilde : κ → ℝ} (hutilde_pos : ∀ i : ι, 0 < utilde i)
    (hvtilde_pos : ∀ j : κ, 0 < vtilde j)
    {I : Finset ι} {J : Finset κ} {γ₁ : ι → ℝ} {γ₂ : κ → ℝ}
    (hγ₁_pos : ∀ i ∉ I, 0 < γ₁ i) (hγ₂_pos : ∀ j ∉ J, 0 < γ₂ j)
    (hZ_ne : HasNonemptyRowsCols Z)
    (hint : ∀ p ∈ Z, ∃ T ∈ RelaxedMarginalsFeasibleSet Z utilde vtilde I J, 0 < T p.1 p.2)
    {Tstar : Matrix ι κ ℝ} (hTstar_allow : Tstar ∈ AllowablePlans Z) :
    (IsMinOn (relaxedMarginalsObj Z K utilde vtilde I J γ₁ γ₂)
        (RelaxedMarginalsFeasibleSet Z utilde vtilde I J) Tstar ∧
      SatisfiesRelaxedMarginals utilde vtilde I J Tstar) ↔
    ∃ (d₁ : ι → ℝ) (d₂ : κ → ℝ),
      (∀ i : ι, 0 < d₁ i) ∧ (∀ j : κ, 0 < d₂ j) ∧
      (∀ p ∈ Z, Tstar p.1 p.2 = d₁ p.1 * d₂ p.2 * K p.1 p.2) ∧
      (∀ i ∈ I, d₁ i = utilde i / ∑ j : κ, K i j * d₂ j) ∧
      (∀ i ∉ I, d₁ i = (utilde i / ∑ j : κ, K i j * d₂ j) ^ (γ₁ i / (1 + γ₁ i))) ∧
      (∀ j ∈ J, d₂ j = vtilde j / ∑ i : ι, d₁ i * K i j) ∧
      (∀ j ∉ J, d₂ j = (vtilde j / ∑ i : ι, d₁ i * K i j) ^ (γ₂ j / (1 + γ₂ j))) := by
  let W := {p // p ∈ Z} ⊕ {i : ι // i ∉ I} ⊕ {j : κ // j ∉ J}
  let xtilde : W → ℝ := margEmbed Z I J K (fun i ↦ utilde i.1) (fun j ↦ vtilde j.1)
  let γ_vec : W → ℝ := margGamma Z I J γ₁ γ₂
  have hxtilde_pos : xtilde ∈ PosOrthant W := by
    rintro (p | i | j)
    · exact hK p.1 p.2
    · exact hutilde_pos i.1
    · exact hvtilde_pos j.1
  have hγ_pos : ∀ w : W, 0 < γ_vec w := by
    rintro (p | i | j)
    · exact zero_lt_one
    · exact hγ₁_pos i.1 i.2
    · exact hγ₂_pos j.1 j.2
  let proj : (W → ℝ) → Matrix ι κ ℝ × ({i : ι // i ∉ I} → ℝ) × ({j : κ // j ∉ J} → ℝ) :=
    fun w ↦
      (Matrix.of fun i j ↦ if h : (i, j) ∈ Z then w (Sum.inl ⟨(i, j), h⟩) else 0,
       fun i ↦ w (Sum.inr (Sum.inl i)),
       fun j ↦ w (Sum.inr (Sum.inr j)))
  have h_embed_proj : ∀ w : W → ℝ, margEmbed Z I J (proj w).1 (proj w).2.1 (proj w).2.2 = w := by
    intro w
    ext x
    rcases x with p | i | j <;> simp [margEmbed, proj]
  have h_weighted_eq : ∀ (T : Matrix ι κ ℝ) (u : {i : ι // i ∉ I} → ℝ) (v : {j : κ // j ∉ J} → ℝ),
      (∀ i (hi : i ∉ I), u ⟨i, hi⟩ = ∑ j : κ, T i j) →
      (∀ j (hj : j ∉ J), v ⟨j, hj⟩ = ∑ i : ι, T i j) →
      weightedKL γ_vec (margEmbed Z I J T u v) xtilde =
        relaxedMarginalsObj Z K utilde vtilde I J γ₁ γ₂ T := by
    intro T u v hu hv
    rw [weightedKL_def, Fintype.sum_sum_type, Fintype.sum_sum_type, relaxedMarginalsObj_def,
      matrixKL_def, add_assoc]
    congr 1
    · rw [← Finset.sum_attach Z]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [γ_vec, margGamma, margEmbed, xtilde]
    · congr 1
      · rw [Finset.sum_subtype (Finset.univ.filter (· ∉ I))
          (fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i)))
          (fun i ↦ γ₁ i * klDivergenceScalar (∑ j : κ, T i j) (utilde i))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [γ_vec, margGamma, margEmbed, xtilde, hu i.1 i.2]
      · rw [Finset.sum_subtype (Finset.univ.filter (· ∉ J))
          (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))
          (fun j ↦ γ₂ j * klDivergenceScalar (∑ i : ι, T i j) (vtilde j))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [γ_vec, margGamma, margEmbed, xtilde, hv j.1 j.2]
  have h_feas_iff : ∀ (T : Matrix ι κ ℝ) (u : {i : ι // i ∉ I} → ℝ) (v : {j : κ // j ∉ J} → ℝ),
      T ∈ AllowablePlans Z → (∀ i, 0 ≤ u i) → (∀ j, 0 ≤ v j) →
      ((∀ l : ι ⊕ κ,
          ∑ w : W, margA Z I J l w * margEmbed Z I J T u v w = margB utilde vtilde I J l) ↔
        (SatisfiesRelaxedMarginals utilde vtilde I J T ∧
          (∀ i : {i : ι // i ∉ I}, u i = ∑ j : κ, T i.1 j) ∧
          (∀ j : {j : κ // j ∉ J}, v j = ∑ i : ι, T i j.1))) := by
    intro T u v hT _ _
    constructor
    · intro hlin
      refine ⟨⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, fun i ↦ ?_, fun j ↦ ?_⟩
      · have h1 := hlin (Sum.inl i)
        rw [marg_sum_formula] at h1
        dsimp [margB] at h1
        simp only [dite_eq_right (not_not.mpr hi), ite_eq_left hi, sub_zero] at h1
        rwa [row_sum_eq_filter_Z hT.2]
      · have h1 := hlin (Sum.inr j)
        rw [marg_sum_formula] at h1
        dsimp [margB] at h1
        simp only [dite_eq_right (not_not.mpr hj), ite_eq_left hj, sub_zero] at h1
        rwa [col_sum_eq_filter_Z hT.2]
      · have h1 := hlin (Sum.inl i.1)
        rw [marg_sum_formula] at h1
        dsimp [margB] at h1
        simp only [dite_eq_left i.2, ite_eq_right i.2] at h1
        rw [row_sum_eq_filter_Z hT.2]
        exact (sub_eq_zero.mp h1).symm
      · have h1 := hlin (Sum.inr j.1)
        rw [marg_sum_formula] at h1
        dsimp [margB] at h1
        simp only [dite_eq_left j.2, ite_eq_right j.2] at h1
        rw [col_sum_eq_filter_Z hT.2]
        exact (sub_eq_zero.mp h1).symm
    · rintro ⟨hrel, hu, hv⟩ (i | j)
      · rw [marg_sum_formula]
        dsimp [margB]
        by_cases hi : i ∈ I
        · simp only [dite_eq_right (not_not.mpr hi), ite_eq_left hi, sub_zero]
          rw [← row_sum_eq_filter_Z hT.2]
          exact hrel.1 i hi
        · simp only [dite_eq_left hi, ite_eq_right hi]
          rw [← row_sum_eq_filter_Z hT.2, hu ⟨i, hi⟩, sub_self]
      · rw [marg_sum_formula]
        dsimp [margB]
        by_cases hj : j ∈ J
        · simp only [dite_eq_right (not_not.mpr hj), ite_eq_left hj, sub_zero]
          rw [← col_sum_eq_filter_Z hT.2]
          exact hrel.2 j hj
        · simp only [dite_eq_left hj, ite_eq_right hj]
          rw [← col_sum_eq_filter_Z hT.2, hv ⟨j, hj⟩, sub_self]
  have hint_W : ∀ w : W, ∃ y ∈ NonnegOrthant W,
      (∀ l : ι ⊕ κ, ∑ u : W, margA Z I J l u * y u = margB utilde vtilde I J l) ∧ 0 < y w := by
    intro w
    by_cases hZ : Z.Nonempty
    · choose T_p hTp_mem hTp_pos using hint
      let c : ℝ := (Z.card : ℝ)⁻¹
      have hc_pos : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hZ))
      let T_all : Matrix ι κ ℝ := Matrix.of fun i j ↦ ∑ p ∈ Z.attach, c * T_p p.1 p.2 i j
      have hT_all_allow : T_all ∈ AllowablePlans Z := by
        refine ⟨fun i j ↦ Finset.sum_nonneg fun p _ ↦
          mul_nonneg hc_pos.le ((hTp_mem p.1 p.2).1.1 i j), fun i j hij ↦ ?_⟩
        dsimp [T_all, Matrix.of_apply]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [(hTp_mem p.1 p.2).1.2 i j hij, mul_zero]
      have hT_all_pos : ∀ p ∈ Z, 0 < T_all p.1 p.2 := by
        intro p hp
        have hterm : c * T_p p hp p.1 p.2 ≤ T_all p.1 p.2 := by
          dsimp [T_all, Matrix.of_apply]
          exact Finset.single_le_sum
            (fun q _ ↦ mul_nonneg hc_pos.le ((hTp_mem q.1 q.2).1.1 p.1 p.2))
            (Finset.mem_attach Z ⟨p, hp⟩)
        exact lt_of_lt_of_le (mul_pos hc_pos (hTp_pos p hp)) hterm
      have hsum_c : (Z.card : ℝ) * c = 1 :=
        mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (Finset.card_pos.mpr hZ).ne')
      have hT_all_rel : SatisfiesRelaxedMarginals utilde vtilde I J T_all := by
        refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
        · dsimp [T_all, Matrix.of_apply]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          have hrow : ∀ p ∈ Z.attach, ∑ j : κ, T_p p.1 p.2 i j = utilde i :=
            fun p _ ↦ (hTp_mem p.1 p.2).2.1 i hi
          rw [Finset.sum_congr rfl fun p hp ↦ by rw [hrow p hp], Finset.sum_const,
            Finset.card_attach, nsmul_eq_mul, ← mul_assoc, mul_comm c, hsum_c, one_mul]
        · dsimp [T_all, Matrix.of_apply]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          have hcol : ∀ p ∈ Z.attach, ∑ i : ι, T_p p.1 p.2 i j = vtilde j :=
            fun p _ ↦ (hTp_mem p.1 p.2).2.2 j hj
          rw [Finset.sum_congr rfl fun p hp ↦ by rw [hcol p hp], Finset.sum_const,
            Finset.card_attach, nsmul_eq_mul, ← mul_assoc, mul_comm c, hsum_c, one_mul]
      let u_all : {i : ι // i ∉ I} → ℝ := fun i ↦ ∑ j : κ, T_all i.1 j
      let v_all : {j : κ // j ∉ J} → ℝ := fun j ↦ ∑ i : ι, T_all i j.1
      have hu_all_pos : ∀ i : {i : ι // i ∉ I}, 0 < u_all i := by
        intro i
        obtain ⟨j₀, hj₀⟩ := hZ_ne.1 i.1
        exact Finset.sum_pos' (fun j _ ↦ hT_all_allow.1 i.1 j)
          ⟨j₀, Finset.mem_univ _, hT_all_pos (i.1, j₀) hj₀⟩
      have hv_all_pos : ∀ j : {j : κ // j ∉ J}, 0 < v_all j := by
        intro j
        obtain ⟨i₀, hi₀⟩ := hZ_ne.2 j.1
        exact Finset.sum_pos' (fun i _ ↦ hT_all_allow.1 i j.1)
          ⟨i₀, Finset.mem_univ _, hT_all_pos (i₀, j.1) hi₀⟩
      refine ⟨margEmbed Z I J T_all u_all v_all, ?_, ?_, ?_⟩
      · rintro (p | i | j)
        · exact hT_all_allow.1 p.1.1 p.1.2
        · exact (hu_all_pos i).le
        · exact (hv_all_pos j).le
      · exact (h_feas_iff T_all u_all v_all hT_all_allow
          (fun i ↦ (hu_all_pos i).le) (fun j ↦ (hv_all_pos j).le)).mpr
          ⟨hT_all_rel, fun _ ↦ rfl, fun _ ↦ rfl⟩
      · rcases w with p | i | j
        · exact hT_all_pos p.1 p.2
        · exact hu_all_pos i
        · exact hv_all_pos j
    · rw [Finset.not_nonempty_iff_eq_empty] at hZ
      subst hZ
      rcases w with ⟨_, hp⟩ | i | j
      · simp at hp
      · obtain ⟨j₀, hj₀⟩ := hZ_ne.1 i.1
        simp at hj₀
      · obtain ⟨i₀, hi₀⟩ := hZ_ne.2 j.1
        simp at hi₀
  let ustar : {i : ι // i ∉ I} → ℝ := fun i ↦ ∑ j : κ, Tstar i.1 j
  let vstar : {j : κ // j ∉ J} → ℝ := fun j ↦ ∑ i : ι, Tstar i j.1
  have hustar_nonneg : ∀ i, 0 ≤ ustar i :=
    fun i ↦ Finset.sum_nonneg fun j _ ↦ hTstar_allow.1 i.1 j
  have hvstar_nonneg : ∀ j, 0 ≤ vstar j :=
    fun j ↦ Finset.sum_nonneg fun i _ ↦ hTstar_allow.1 i j.1
  have hwstar_nonneg : margEmbed Z I J Tstar ustar vstar ∈ NonnegOrthant W := by
    rintro (p | i | j)
    · exact hTstar_allow.1 p.1.1 p.1.2
    · exact hustar_nonneg i
    · exact hvstar_nonneg j
  let e := Fintype.equivFin (ι ⊕ κ)
  have h2_fin := isMinOn_weightedKL_iff_exists_scaling hxtilde_pos hγ_pos
    (fun l ↦ margA Z I J (e.symm l)) (fun l ↦ margB utilde vtilde I J (e.symm l))
    (fun w ↦ by
      obtain ⟨y, hy0, hylin, hyw⟩ := hint_W w
      exact ⟨y, hy0, fun l ↦ hylin (e.symm l), hyw⟩)
    hwstar_nonneg
  have h2 : (IsMinOn (fun w ↦ weightedKL γ_vec w xtilde)
        (NonnegOrthant W ∩ {w | ∀ l : ι ⊕ κ, ∑ u : W, margA Z I J l u * w u =
          margB utilde vtilde I J l})
        (margEmbed Z I J Tstar ustar vstar) ∧
      ∀ l : ι ⊕ κ, ∑ u : W, margA Z I J l u * margEmbed Z I J Tstar ustar vstar u =
        margB utilde vtilde I J l) ↔
      ∃ d : ι ⊕ κ → ℝ, (∀ l : ι ⊕ κ, 0 < d l) ∧
        (∀ w : W, margEmbed Z I J Tstar ustar vstar w =
          (∏ l : ι ⊕ κ, (d l) ^ (margA Z I J l w / γ_vec w)) * xtilde w) ∧
        (∀ l : ι ⊕ κ, ∑ u : W, margA Z I J l u * margEmbed Z I J Tstar ustar vstar u =
          margB utilde vtilde I J l) := by
    have hset_eq : (NonnegOrthant W ∩ {w | ∀ l : ι ⊕ κ, ∑ u : W, margA Z I J l u * w u =
        margB utilde vtilde I J l}) =
        (NonnegOrthant W ∩ {w | ∀ l : Fin (Fintype.card (ι ⊕ κ)),
          ∑ u : W, margA Z I J (e.symm l) u * w u = margB utilde vtilde I J (e.symm l)}) := by
      ext w
      simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
      intro _
      exact ⟨fun h l ↦ h (e.symm l), fun h l ↦ by simpa using h (e l)⟩
    rw [hset_eq]
    constructor
    · rintro ⟨hmin, heq⟩
      obtain ⟨d_fin, hd_pos, hrep, hlin_fin⟩ := h2_fin.mp ⟨hmin, fun l ↦ heq (e.symm l)⟩
      refine ⟨fun l ↦ d_fin (e l), fun l ↦ hd_pos (e l), fun w ↦ ?_, fun l ↦ ?_⟩
      · rw [hrep w, ← Equiv.prod_comp e (fun l ↦ (d_fin l) ^ (margA Z I J (e.symm l) w / γ_vec w))]
        simp
      · simpa using hlin_fin (e l)
    · rintro ⟨d, hd_pos, hrep, hlin⟩
      have hmp := h2_fin.mpr
        ⟨fun l ↦ d (e.symm l), fun l ↦ hd_pos (e.symm l), fun w ↦ ?_, fun l ↦ hlin (e.symm l)⟩
      · exact ⟨hmp.1, fun l ↦ by simpa using hmp.2 (e l)⟩
      · rw [hrep w,
          ← Equiv.prod_comp e (fun l ↦ (d (e.symm l)) ^ (margA Z I J (e.symm l) w / γ_vec w))]
        simp
  have h_prod_Z : ∀ (d : ι ⊕ κ → ℝ) (p : Z),
      (∏ l : ι ⊕ κ, (d l) ^ (margA Z I J l (Sum.inl p) / γ_vec (Sum.inl p))) * xtilde (Sum.inl p) =
        d (Sum.inl p.1.1) * d (Sum.inr p.1.2) * K p.1.1 p.1.2 := by
    intro d p
    rw [Fintype.prod_sum_type]
    have h1 : (∏ i : ι, (d (Sum.inl i)) ^ (margA Z I J (Sum.inl i) (Sum.inl p) / 1)) =
        d (Sum.inl p.1.1) := by
      have hsplit : ∀ i ∈ (Finset.univ : Finset ι),
          (d (Sum.inl i)) ^ (margA Z I J (Sum.inl i) (Sum.inl p) / 1) =
            if i = p.1.1 then d (Sum.inl p.1.1) else 1 := by
        intro i _
        by_cases hi : i = p.1.1
        · subst hi; simp [margA]
        · have hne : p.1.1 ≠ i := Ne.symm hi
          simp [margA, hi, hne]
      rw [Finset.prod_congr rfl hsplit, Finset.prod_ite_eq']
      simp
    have h2' : (∏ j : κ, (d (Sum.inr j)) ^ (margA Z I J (Sum.inr j) (Sum.inl p) / 1)) =
        d (Sum.inr p.1.2) := by
      have hsplit : ∀ j ∈ (Finset.univ : Finset κ),
          (d (Sum.inr j)) ^ (margA Z I J (Sum.inr j) (Sum.inl p) / 1) =
            if j = p.1.2 then d (Sum.inr p.1.2) else 1 := by
        intro j _
        by_cases hj : j = p.1.2
        · subst hj; simp [margA]
        · have hne : p.1.2 ≠ j := Ne.symm hj
          simp [margA, hj, hne]
      rw [Finset.prod_congr rfl hsplit, Finset.prod_ite_eq']
      simp
    dsimp only [γ_vec, margGamma, xtilde, margEmbed, Sum.elim_inl]
    rw [h1, h2']
  have h_prod_u : ∀ (d : ι ⊕ κ → ℝ) (i : {i : ι // i ∉ I}),
      (∏ l : ι ⊕ κ,
          (d l) ^ (margA Z I J l (Sum.inr (Sum.inl i)) / γ_vec (Sum.inr (Sum.inl i)))) *
        xtilde (Sum.inr (Sum.inl i)) =
        (d (Sum.inl i.1)) ^ (-1 / γ₁ i.1) * utilde i.1 := by
    intro d i
    rw [Fintype.prod_sum_type]
    have h1 : (∏ i' : ι,
        (d (Sum.inl i')) ^ (margA Z I J (Sum.inl i') (Sum.inr (Sum.inl i)) / γ₁ i.1)) =
        (d (Sum.inl i.1)) ^ (-1 / γ₁ i.1) := by
      have hsplit : ∀ i' ∈ (Finset.univ : Finset ι),
          (d (Sum.inl i')) ^ (margA Z I J (Sum.inl i') (Sum.inr (Sum.inl i)) / γ₁ i.1) =
            if i' = i.1 then (d (Sum.inl i.1)) ^ (-1 / γ₁ i.1) else 1 := by
        intro i' _
        by_cases hi : i' = i.1
        · subst hi; simp [margA]
        · have hne : i.1 ≠ i' := Ne.symm hi
          simp [margA, hi, hne]
      rw [Finset.prod_congr rfl hsplit, Finset.prod_ite_eq']
      simp
    have h2' : (∏ j' : κ,
        (d (Sum.inr j')) ^ (margA Z I J (Sum.inr j') (Sum.inr (Sum.inl i)) / γ₁ i.1)) = 1 := by
      simp [margA]
    dsimp only [γ_vec, margGamma, xtilde, margEmbed, Sum.elim_inr, Sum.elim_inl]
    rw [h1, h2', mul_one]
  have h_prod_v : ∀ (d : ι ⊕ κ → ℝ) (j : {j : κ // j ∉ J}),
      (∏ l : ι ⊕ κ,
          (d l) ^ (margA Z I J l (Sum.inr (Sum.inr j)) / γ_vec (Sum.inr (Sum.inr j)))) *
        xtilde (Sum.inr (Sum.inr j)) =
        (d (Sum.inr j.1)) ^ (-1 / γ₂ j.1) * vtilde j.1 := by
    intro d j
    rw [Fintype.prod_sum_type]
    have h1 : (∏ i' : ι,
        (d (Sum.inl i')) ^ (margA Z I J (Sum.inl i') (Sum.inr (Sum.inr j)) / γ₂ j.1)) = 1 := by
      simp [margA]
    have h2' : (∏ j' : κ,
        (d (Sum.inr j')) ^ (margA Z I J (Sum.inr j') (Sum.inr (Sum.inr j)) / γ₂ j.1)) =
        (d (Sum.inr j.1)) ^ (-1 / γ₂ j.1) := by
      have hsplit : ∀ j' ∈ (Finset.univ : Finset κ),
          (d (Sum.inr j')) ^ (margA Z I J (Sum.inr j') (Sum.inr (Sum.inr j)) / γ₂ j.1) =
            if j' = j.1 then (d (Sum.inr j.1)) ^ (-1 / γ₂ j.1) else 1 := by
        intro j' _
        by_cases hj : j' = j.1
        · subst hj; simp [margA]
        · have hne : j.1 ≠ j' := Ne.symm hj
          simp [margA, hj, hne]
      rw [Finset.prod_congr rfl hsplit, Finset.prod_ite_eq']
      simp
    dsimp only [γ_vec, margGamma, xtilde, margEmbed, Sum.elim_inr]
    rw [h1, h2', one_mul]
  constructor
  · rintro ⟨hTstar_min, hTstar_rel⟩
    have hw_min : IsMinOn (fun w ↦ weightedKL γ_vec w xtilde)
        (NonnegOrthant W ∩
          {w | ∀ l : ι ⊕ κ, ∑ u : W, margA Z I J l u * w u = margB utilde vtilde I J l})
        (margEmbed Z I J Tstar ustar vstar) := by
      intro w hw
      let q := proj w
      have hq_allow : q.1 ∈ AllowablePlans Z := by
        refine ⟨fun i j ↦ ?_, fun i j hij ↦ by simp [q, proj, hij]⟩
        dsimp [q, proj]
        split_ifs with h
        · exact hw.1 (Sum.inl ⟨(i, j), h⟩)
        · exact le_rfl
      have hw2 : ∀ l : ι ⊕ κ,
          ∑ u : W, margA Z I J l u * margEmbed Z I J q.1 q.2.1 q.2.2 u =
            margB utilde vtilde I J l := by
        intro l
        rw [h_embed_proj w]
        exact hw.2 l
      have hq_rel := (h_feas_iff q.1 q.2.1 q.2.2 hq_allow
        (fun i ↦ hw.1 (Sum.inr (Sum.inl i))) (fun j ↦ hw.1 (Sum.inr (Sum.inr j)))).mp hw2
      have hle : relaxedMarginalsObj Z K utilde vtilde I J γ₁ γ₂ Tstar ≤
          relaxedMarginalsObj Z K utilde vtilde I J γ₁ γ₂ q.1 := hTstar_min ⟨hq_allow, hq_rel.1⟩
      rw [← h_weighted_eq Tstar ustar vstar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
        ← h_weighted_eq q.1 q.2.1 q.2.2 (fun i hi ↦ hq_rel.2.1 ⟨i, hi⟩)
          (fun j hj ↦ hq_rel.2.2 ⟨j, hj⟩), h_embed_proj w] at hle
      exact hle
    have hw_lin := (h_feas_iff Tstar ustar vstar hTstar_allow hustar_nonneg hvstar_nonneg).mpr
      ⟨hTstar_rel, fun _ ↦ rfl, fun _ ↦ rfl⟩
    obtain ⟨d, hd_pos, hrep, hlin_d⟩ := h2.mp ⟨hw_min, hw_lin⟩
    let d₁ : ι → ℝ := fun i ↦ d (Sum.inl i)
    let d₂ : κ → ℝ := fun j ↦ d (Sum.inr j)
    have hd₁_pos : ∀ i, 0 < d₁ i := fun i ↦ hd_pos (Sum.inl i)
    have hd₂_pos : ∀ j, 0 < d₂ j := fun j ↦ hd_pos (Sum.inr j)
    have hT_rep : ∀ p ∈ Z, Tstar p.1 p.2 = d₁ p.1 * d₂ p.2 * K p.1 p.2 := by
      intro p hp
      have h1 := hrep (Sum.inl ⟨p, hp⟩)
      rw [h_prod_Z] at h1
      exact h1
    have hsum_row : ∀ i : ι, (∑ j : κ, K i j * d₂ j) * d₁ i = ∑ j : κ, Tstar i j := by
      intro i
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : (i, j) ∈ Z
      · rw [hT_rep (i, j) hij]; ring
      · rw [hK_zero i j hij, hTstar_allow.2 i j hij]; ring
    have hsum_row_pos : ∀ i : ι, 0 < ∑ j : κ, K i j * d₂ j := by
      intro i
      obtain ⟨j₀, hj₀⟩ := hZ_ne.1 i
      exact Finset.sum_pos'
        (fun j _ ↦ by
          by_cases hij : (i, j) ∈ Z
          · exact mul_nonneg (hK (i, j) hij).le (hd₂_pos j).le
          · rw [hK_zero i j hij, zero_mul])
        ⟨j₀, Finset.mem_univ _, mul_pos (hK (i, j₀) hj₀) (hd₂_pos j₀)⟩
    have hsum_col : ∀ j : κ, (∑ i : ι, d₁ i * K i j) * d₂ j = ∑ i : ι, Tstar i j := by
      intro j
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : (i, j) ∈ Z
      · rw [hT_rep (i, j) hij]; ring
      · rw [hK_zero i j hij, hTstar_allow.2 i j hij]; ring
    have hsum_col_pos : ∀ j : κ, 0 < ∑ i : ι, d₁ i * K i j := by
      intro j
      obtain ⟨i₀, hi₀⟩ := hZ_ne.2 j
      exact Finset.sum_pos'
        (fun i _ ↦ by
          by_cases hij : (i, j) ∈ Z
          · exact mul_nonneg (hd₁_pos i).le (hK (i, j) hij).le
          · rw [hK_zero i j hij, mul_zero])
        ⟨i₀, Finset.mem_univ _, mul_pos (hd₁_pos i₀) (hK (i₀, j) hi₀)⟩
    refine ⟨d₁, d₂, hd₁_pos, hd₂_pos, hT_rep, fun i hi ↦ ?_, fun i hi ↦ ?_,
      fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hrow_i : (∑ j : κ, K i j * d₂ j) * d₁ i = utilde i := by
        rw [hsum_row i]; exact hTstar_rel.1 i hi
      exact eq_div_of_mul_eq (hsum_row_pos i).ne' (by linarith)
    · have hu_i : ustar ⟨i, hi⟩ = (d₁ i) ^ (-1 / γ₁ i) * utilde i := by
        have h1 := hrep (Sum.inr (Sum.inl ⟨i, hi⟩))
        rw [h_prod_u] at h1
        exact h1
      have hmul_eq : d₁ i * ∑ j : κ, K i j * d₂ j = (d₁ i) ^ (-1 / γ₁ i) * utilde i := by
        rw [mul_comm, hsum_row i]; exact hu_i
      exact rpow_eq_div_rpow_of_pos (hd₁_pos i) (hsum_row_pos i)
        (hγ₁_pos i hi) hmul_eq
    · have hcol_j : (∑ i : ι, d₁ i * K i j) * d₂ j = vtilde j := by
        rw [hsum_col j]; exact hTstar_rel.2 j hj
      exact eq_div_of_mul_eq (hsum_col_pos j).ne' (by linarith)
    · have hv_j : vstar ⟨j, hj⟩ = (d₂ j) ^ (-1 / γ₂ j) * vtilde j := by
        have h1 := hrep (Sum.inr (Sum.inr ⟨j, hj⟩))
        rw [h_prod_v] at h1
        exact h1
      have hmul_eq : d₂ j * ∑ i : ι, d₁ i * K i j = (d₂ j) ^ (-1 / γ₂ j) * vtilde j := by
        rw [mul_comm, hsum_col j]; exact hv_j
      exact rpow_eq_div_rpow_of_pos (hd₂_pos j) (hsum_col_pos j)
        (hγ₂_pos j hj) hmul_eq
  · rintro ⟨d₁, d₂, hd₁_pos, hd₂_pos, hT_rep, hd₁_in, hd₁_out, hd₂_in, hd₂_out⟩
    let d : ι ⊕ κ → ℝ := Sum.elim d₁ d₂
    have hd_pos : ∀ l : ι ⊕ κ, 0 < d l := by
      rintro (i | j)
      · exact hd₁_pos i
      · exact hd₂_pos j
    have hsum_row : ∀ i : ι, ∑ j : κ, Tstar i j = d₁ i * ∑ j : κ, K i j * d₂ j := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : (i, j) ∈ Z
      · rw [hT_rep (i, j) hij]; ring
      · rw [hK_zero i j hij, hTstar_allow.2 i j hij]; ring
    have hsum_row_pos : ∀ i : ι, 0 < ∑ j : κ, K i j * d₂ j := by
      intro i
      obtain ⟨j₀, hj₀⟩ := hZ_ne.1 i
      exact Finset.sum_pos'
        (fun j _ ↦ by
          by_cases hij : (i, j) ∈ Z
          · exact mul_nonneg (hK (i, j) hij).le (hd₂_pos j).le
          · rw [hK_zero i j hij, zero_mul])
        ⟨j₀, Finset.mem_univ _, mul_pos (hK (i, j₀) hj₀) (hd₂_pos j₀)⟩
    have hsum_col : ∀ j : κ, ∑ i : ι, Tstar i j = d₂ j * ∑ i : ι, d₁ i * K i j := by
      intro j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : (i, j) ∈ Z
      · rw [hT_rep (i, j) hij]; ring
      · rw [hK_zero i j hij, hTstar_allow.2 i j hij]; ring
    have hsum_col_pos : ∀ j : κ, 0 < ∑ i : ι, d₁ i * K i j := by
      intro j
      obtain ⟨i₀, hi₀⟩ := hZ_ne.2 j
      exact Finset.sum_pos'
        (fun i _ ↦ by
          by_cases hij : (i, j) ∈ Z
          · exact mul_nonneg (hd₁_pos i).le (hK (i, j) hij).le
          · rw [hK_zero i j hij, mul_zero])
        ⟨i₀, Finset.mem_univ _, mul_pos (hd₁_pos i₀) (hK (i₀, j) hi₀)⟩
    have hTstar_rel : SatisfiesRelaxedMarginals utilde vtilde I J Tstar := by
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hsum_row i, hd₁_in i hi]
        exact div_mul_cancel₀ _ (hsum_row_pos i).ne'
      · rw [hsum_col j, hd₂_in j hj]
        exact div_mul_cancel₀ _ (hsum_col_pos j).ne'
    have hrep_W : ∀ w : W,
        margEmbed Z I J Tstar ustar vstar w =
          (∏ l : ι ⊕ κ, (d l) ^ (margA Z I J l w / γ_vec w)) * xtilde w := by
      rintro (p | i | j)
      · rw [h_prod_Z]
        exact hT_rep p.1 p.2
      · rw [h_prod_u]
        dsimp only [margEmbed, Sum.elim_inr, Sum.elim_inl, ustar, d]
        rw [hsum_row i.1]
        exact eq_of_rpow_eq_div_rpow (hd₁_pos i.1) (hutilde_pos i.1) (hsum_row_pos i.1)
          (hγ₁_pos i.1 i.2) (hd₁_out i.1 i.2)
      · rw [h_prod_v]
        dsimp only [margEmbed, Sum.elim_inr, vstar, d]
        rw [hsum_col j.1]
        exact eq_of_rpow_eq_div_rpow (hd₂_pos j.1) (hvtilde_pos j.1) (hsum_col_pos j.1)
          (hγ₂_pos j.1 j.2) (hd₂_out j.1 j.2)
    have hlin_W : ∀ l : ι ⊕ κ,
        ∑ w : W, margA Z I J l w *
            ((∏ l' : ι ⊕ κ, (d l') ^ (margA Z I J l' w / γ_vec w)) * xtilde w) =
          margB utilde vtilde I J l := by
      intro l
      simp_rw [← hrep_W]
      exact (h_feas_iff Tstar ustar vstar hTstar_allow hustar_nonneg hvstar_nonneg).mpr
        ⟨hTstar_rel, fun _ ↦ rfl, fun _ ↦ rfl⟩ l
    have hw_min := (h2.mpr ⟨d, hd_pos, hrep_W, fun l ↦ by simp only [hrep_W]; exact hlin_W l⟩).1
    refine ⟨fun T hT ↦ ?_, hTstar_rel⟩
    let uT : {i : ι // i ∉ I} → ℝ := fun i ↦ ∑ j : κ, T i.1 j
    let vT : {j : κ // j ∉ J} → ℝ := fun j ↦ ∑ i : ι, T i j.1
    have hwT_mem : margEmbed Z I J T uT vT ∈ NonnegOrthant W ∩
        {w | ∀ l : ι ⊕ κ, ∑ u : W, margA Z I J l u * w u = margB utilde vtilde I J l} := by
      refine ⟨?_, ?_⟩
      · rintro (p | i | j)
        · exact hT.1.1 p.1.1 p.1.2
        · exact Finset.sum_nonneg fun j _ ↦ hT.1.1 i.1 j
        · exact Finset.sum_nonneg fun i _ ↦ hT.1.1 i j.1
      · exact (h_feas_iff T uT vT hT.1
          (fun i ↦ Finset.sum_nonneg fun j _ ↦ hT.1.1 i.1 j)
          (fun j ↦ Finset.sum_nonneg fun i _ ↦ hT.1.1 i j.1)).mpr
          ⟨hT.2, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hle : weightedKL γ_vec (margEmbed Z I J Tstar ustar vstar) xtilde ≤
        weightedKL γ_vec (margEmbed Z I J T uT vT) xtilde := hw_min hwT_mem
    rwa [h_weighted_eq Tstar ustar vstar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
      h_weighted_eq T uT vT (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)] at hle

omit [DecidableEq ι] [DecidableEq κ] in
/-- Bridge to `TauCeti`'s `Matrix.IsDiagonalScaling`: when `Z = Finset.univ`, any plan
satisfying the Lemma 2b scaling representation `T^*_{ij} = d_{1i} d_{2j} K_{ij}` is a diagonal
scaling of `K`. -/
theorem isDiagonalScaling_of_univ_scaling {K T : Matrix ι κ ℝ}
    {d₁ : ι → ℝ} {d₂ : κ → ℝ}
    (hrep : ∀ p ∈ (Finset.univ : Finset (ι × κ)), T p.1 p.2 = d₁ p.1 * d₂ p.2 * K p.1 p.2) :
    Matrix.IsDiagonalScaling T K d₁ d₂ := by
  rw [Matrix.isDiagonalScaling_def]
  intro i j
  have h1 := hrep (i, j) (Finset.mem_univ _)
  linarith [show d₁ i * d₂ j * K i j = d₁ i * K i j * d₂ j by ring]

/-- **Remark after Lemma 2b** (`arxiv.tex` Section 4.2): if a minimizer `T^*` of
`\eqref{eq:GenOpt}` vanishes at `(i, j) ∈ Z`, then `T_{ij} = 0` for every feasible plan
`T ∈ RelaxedMarginalsFeasibleSet Z utilde vtilde I J`. -/
theorem relaxedMarginals_boundary_zero_of_isMinOn
    {Z : Finset (ι × κ)} {K : Matrix ι κ ℝ} (hK : ∀ p ∈ Z, 0 < K p.1 p.2)
    {utilde : ι → ℝ} {vtilde : κ → ℝ} (hutilde_pos : ∀ i : ι, 0 < utilde i)
    (hvtilde_pos : ∀ j : κ, 0 < vtilde j)
    {I : Finset ι} {J : Finset κ} {γ₁ : ι → ℝ} {γ₂ : κ → ℝ}
    (hγ₁_pos : ∀ i ∉ I, 0 < γ₁ i) (hγ₂_pos : ∀ j ∉ J, 0 < γ₂ j)
    {Tstar : Matrix ι κ ℝ} (hTstar_mem : Tstar ∈ RelaxedMarginalsFeasibleSet Z utilde vtilde I J)
    (hTstar_min : IsMinOn (relaxedMarginalsObj Z K utilde vtilde I J γ₁ γ₂)
      (RelaxedMarginalsFeasibleSet Z utilde vtilde I J) Tstar)
    {p : ι × κ} (hpZ : p ∈ Z) (hp0 : Tstar p.1 p.2 = 0)
    {T : Matrix ι κ ℝ} (hT_mem : T ∈ RelaxedMarginalsFeasibleSet Z utilde vtilde I J) :
    T p.1 p.2 = 0 := by
  let W := {q // q ∈ Z} ⊕ {i : ι // i ∉ I} ⊕ {j : κ // j ∉ J}
  let xtilde : W → ℝ := margEmbed Z I J K (fun i ↦ utilde i.1) (fun j ↦ vtilde j.1)
  let γ_vec : W → ℝ := margGamma Z I J γ₁ γ₂
  have hxtilde_pos : xtilde ∈ PosOrthant W := by
    rintro (q | i | j)
    · exact hK q.1 q.2
    · exact hutilde_pos i.1
    · exact hvtilde_pos j.1
  have hγ_pos : ∀ w : W, 0 < γ_vec w := by
    rintro (q | i | j)
    · exact zero_lt_one
    · exact hγ₁_pos i.1 i.2
    · exact hγ₂_pos j.1 j.2
  let C : Set (W → ℝ) :=
    {w | ∀ l : ι ⊕ κ, ∑ u : W, margA Z I J l u * w u = margB utilde vtilde I J l}
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b _ _ hab l
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : ∑ u : W, margA Z I J l u * (a * x u + b * y u) =
        a * (∑ u : W, margA Z I J l u * x u) + b * (∑ u : W, margA Z I J l u * y u) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hsplit, hx l, hy l]
    calc a * margB utilde vtilde I J l + b * margB utilde vtilde I J l
        = (a + b) * margB utilde vtilde I J l := by ring
      _ = margB utilde vtilde I J l := by rw [hab, one_mul]
  let proj : (W → ℝ) → Matrix ι κ ℝ :=
    fun w ↦ Matrix.of fun i j ↦ if h : (i, j) ∈ Z then w (Sum.inl ⟨(i, j), h⟩) else 0
  have h_weighted_eq : ∀ (M : Matrix ι κ ℝ), M ∈ AllowablePlans Z →
      weightedKL γ_vec
        (margEmbed Z I J M (fun i ↦ ∑ j : κ, M i.1 j) (fun j ↦ ∑ i : ι, M i j.1)) xtilde =
      relaxedMarginalsObj Z K utilde vtilde I J γ₁ γ₂ M := by
    intro M _
    rw [weightedKL_def, Fintype.sum_sum_type, Fintype.sum_sum_type, relaxedMarginalsObj_def,
      matrixKL_def, add_assoc]
    congr 1
    · rw [← Finset.sum_attach Z]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [γ_vec, margGamma, margEmbed, xtilde]
    · congr 1
      · rw [Finset.sum_subtype (Finset.univ.filter (· ∉ I))
          (fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i)))
          (fun i ↦ γ₁ i * klDivergenceScalar (∑ j : κ, M i j) (utilde i))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [γ_vec, margGamma, margEmbed, xtilde]
      · rw [Finset.sum_subtype (Finset.univ.filter (· ∉ J))
          (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))
          (fun j ↦ γ₂ j * klDivergenceScalar (∑ i : ι, M i j) (vtilde j))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [γ_vec, margGamma, margEmbed, xtilde]
  have h_mem_C : ∀ (M : Matrix ι κ ℝ),
      M ∈ RelaxedMarginalsFeasibleSet Z utilde vtilde I J →
      margEmbed Z I J M (fun i ↦ ∑ j : κ, M i.1 j) (fun j ↦ ∑ i : ι, M i j.1) ∈
        C ∩ NonnegOrthant W := by
    intro M hM
    refine ⟨fun l ↦ ?_, ?_⟩
    · rcases l with i | j
      · rw [marg_sum_formula]
        dsimp only [margB]
        by_cases hi : i ∈ I
        · simp only [dite_eq_right (not_not.mpr hi), ite_eq_left hi, sub_zero]
          rw [← row_sum_eq_filter_Z hM.1.2]
          exact hM.2.1 i hi
        · simp only [dite_eq_left hi, ite_eq_right hi]
          rw [← row_sum_eq_filter_Z hM.1.2, sub_self]
      · rw [marg_sum_formula]
        dsimp only [margB]
        by_cases hj : j ∈ J
        · simp only [dite_eq_right (not_not.mpr hj), ite_eq_left hj, sub_zero]
          rw [← col_sum_eq_filter_Z hM.1.2]
          exact hM.2.2 j hj
        · simp only [dite_eq_left hj, ite_eq_right hj]
          rw [← col_sum_eq_filter_Z hM.1.2, sub_self]
    · rintro (q | i | j)
      · exact hM.1.1 q.1.1 q.1.2
      · exact Finset.sum_nonneg fun j _ ↦ hM.1.1 i.1 j
      · exact Finset.sum_nonneg fun i _ ↦ hM.1.1 i j.1
  have hwstar_min : IsMinOn (fun w ↦ weightedKL γ_vec w xtilde) (C ∩ NonnegOrthant W)
      (margEmbed Z I J Tstar (fun i ↦ ∑ j : κ, Tstar i.1 j) (fun j ↦ ∑ i : ι, Tstar i j.1)) := by
    intro w hw
    have hw_decomp : w = margEmbed Z I J (proj w)
        (fun i' ↦ w (Sum.inr (Sum.inl i'))) (fun j' ↦ w (Sum.inr (Sum.inr j'))) := by
      ext x
      rcases x with q | i' | j'
      · simp [margEmbed, proj]
      · rfl
      · rfl
    have hM_mem : proj w ∈ RelaxedMarginalsFeasibleSet Z utilde vtilde I J := by
      refine ⟨⟨fun i j ↦ ?_, fun i j hij ↦ by dsimp [proj]; exact dite_eq_right hij⟩,
        ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩⟩
      · dsimp [proj]; split_ifs with h
        · exact hw.2 (Sum.inl ⟨(i, j), h⟩)
        · exact le_rfl
      · rw [row_sum_eq_filter_Z (fun i' j' hij' ↦ by dsimp [proj]; exact dite_eq_right hij')]
        have h1 := hw.1 (Sum.inl i)
        rw [hw_decomp, marg_sum_formula] at h1
        dsimp [margB] at h1
        simp only [dite_eq_right (not_not.mpr hi), ite_eq_left hi, sub_zero] at h1
        exact h1
      · rw [col_sum_eq_filter_Z (fun i' j' hij' ↦ by dsimp [proj]; exact dite_eq_right hij')]
        have h1 := hw.1 (Sum.inr j)
        rw [hw_decomp, marg_sum_formula] at h1
        dsimp [margB] at h1
        simp only [dite_eq_right (not_not.mpr hj), ite_eq_left hj, sub_zero] at h1
        exact h1
    have hw_eq : margEmbed Z I J (proj w)
        (fun i ↦ ∑ j : κ, proj w i.1 j) (fun j ↦ ∑ i : ι, proj w i j.1) = w := by
      ext x
      rcases x with q | ⟨i, hi⟩ | ⟨j, hj⟩
      · simp [margEmbed, proj]
      · dsimp only [margEmbed, Sum.elim_inr, Sum.elim_inl]
        rw [row_sum_eq_filter_Z (fun i' j' hij' ↦ by dsimp [proj]; exact dite_eq_right hij')]
        have h1 := hw.1 (Sum.inl i)
        rw [hw_decomp, marg_sum_formula] at h1
        dsimp [margB] at h1
        simp only [dite_eq_left hi, ite_eq_right hi] at h1
        exact sub_eq_zero.mp h1
      · dsimp only [margEmbed, Sum.elim_inr]
        rw [col_sum_eq_filter_Z (fun i' j' hij' ↦ by dsimp [proj]; exact dite_eq_right hij')]
        have h1 := hw.1 (Sum.inr j)
        rw [hw_decomp, marg_sum_formula] at h1
        dsimp [margB] at h1
        simp only [dite_eq_left hj, ite_eq_right hj] at h1
        exact sub_eq_zero.mp h1
    have hle : relaxedMarginalsObj Z K utilde vtilde I J γ₁ γ₂ Tstar ≤
        relaxedMarginalsObj Z K utilde vtilde I J γ₁ γ₂ (proj w) := hTstar_min hM_mem
    rw [← h_weighted_eq Tstar hTstar_mem.1, ← h_weighted_eq (proj w) hM_mem.1, hw_eq] at hle
    exact hle
  have hzero := boundary_zero_of_isMinOn_weightedKL hC_conv hxtilde_pos hγ_pos
    (h_mem_C Tstar hTstar_mem) hwstar_min (i₀ := Sum.inl ⟨p, hpZ⟩) hp0
    (x := margEmbed Z I J T (fun i ↦ ∑ j : κ, T i.1 j) (fun j ↦ ∑ i : ι, T i j.1))
    (h_mem_C T hT_mem)
  simpa [margEmbed] using hzero

end Lemma2b

/-! ### Algorithm 3, Subsection 5.2, and Algorithm 4 -/

section Algorithms3And4

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Row step multiplier `c_{1i}(k+1)` for **Algorithm 3** (Eq. `(31)`). -/
noncomputable def alg3RowMult (utilde : ι → ℝ) (I : Finset ι) (γ₁ : ι → ℝ)
    (T : Matrix ι κ ℝ) (u : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ I then utilde i / ∑ j : κ, T i j
  else (u i / ∑ j : κ, T i j) ^ (γ₁ i / (1 + γ₁ i))

/-- Column step multiplier `c_{2j}(k+1)` for **Algorithm 3** (Eq. `(31)`). -/
noncomputable def alg3ColMult (vtilde : κ → ℝ) (J : Finset κ) (γ₂ : κ → ℝ)
    (T : Matrix ι κ ℝ) (v : κ → ℝ) (c₁ : ι → ℝ) (j : κ) : ℝ :=
  if j ∈ J then vtilde j / ∑ i : ι, c₁ i * T i j
  else (v j / ∑ i : ι, c₁ i * T i j) ^ (γ₂ j / (1 + γ₂ j))

/-- **Algorithm 3** (`\eqref{eq:c_1Iterate}`--Eq. `(31)`): alternating row/column scaling
sequence `(T(k), u(k), v(k))` initialized at `(K|_Z, \tilde{u}, \tilde{v})`. -/
noncomputable def alg3Seq (Z : Finset (ι × κ)) (K : Matrix ι κ ℝ)
    (utilde : ι → ℝ) (vtilde : κ → ℝ) (I : Finset ι) (J : Finset κ)
    (γ₁ : ι → ℝ) (γ₂ : κ → ℝ) :
    ℕ → Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ)
  | 0 => (Matrix.of fun i j ↦ if (i, j) ∈ Z then K i j else 0, utilde, vtilde)
  | k + 1 =>
    let prev := alg3Seq Z K utilde vtilde I J γ₁ γ₂ k
    let T_k := prev.1
    let u_k := prev.2.1
    let v_k := prev.2.2
    let c₁ := alg3RowMult utilde I γ₁ T_k u_k
    let u_next : ι → ℝ := fun i ↦ if i ∈ I then u_k i else (c₁ i) ^ (-1 / γ₁ i) * u_k i
    let c₂ := alg3ColMult vtilde J γ₂ T_k v_k c₁
    let v_next : κ → ℝ := fun j ↦ if j ∈ J then v_k j else (c₂ j) ^ (-1 / γ₂ j) * v_k j
    let T_next : Matrix ι κ ℝ := Matrix.of fun i j ↦ if (i, j) ∈ Z then c₁ i * T_k i j * c₂ j else 0
    (T_next, u_next, v_next)

omit [Fintype ι] in
/-- **Subsection 5.2, Eqs. `(38)`--`(39)`**: a single hard row constraint
step of Algorithm 1 multiplies row `i ∈ I` by `c_{1i} = \tilde{u}_i / \sum_j t_{ij}` and leaves
all other variables unchanged. -/
theorem alg1_hardRow_step {N N₁ : ℕ} (hN : N₁ ≤ N)
    {Z : Finset (ι × κ)} {a : Fin N → Matrix ι κ ℝ} {btilde γ : Fin N → ℝ}
    {utilde : ι → ℝ} {l : Fin N} (hl : N₁ ≤ l.val) {i₀ : ι}
    (ha_row : ∀ i j, a l i j = if i = i₀ then 1 else 0) (hb_row : btilde l = utilde i₀)
    {T : Matrix ι κ ℝ} (hT_zero : ∀ i j, (i, j) ∉ Z → T i j = 0)
    (hrow_pos : 0 < ∑ j : κ, T i₀ j) (hu_pos : 0 < utilde i₀) (b : Fin N₁ → ℝ) :
    let c := utilde i₀ / ∑ j : κ, T i₀ j
    alg1StepMult hN Z a btilde γ l T b = c ∧
      (Matrix.of fun i j ↦
          if (i, j) ∈ Z then (alg1StepMult hN Z a btilde γ l T b) ^ (a l i j) * T i j else 0) =
        Matrix.of fun i j ↦ if i = i₀ then c * T i j else T i j := by
  classical
  intro c
  have hsum : ∀ x : ℝ, 0 < x →
      ∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2) = (∑ j : κ, T i₀ j) * x := by
    intro x _
    have h1 : (∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2)) =
        (∑ p ∈ Z with p.1 = i₀, T p.1 p.2) * x := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ha_row p.1 p.2]
      split_ifs <;> simp
    rw [h1, ← row_sum_eq_filter_Z hT_zero i₀]
  have hc_pos : 0 < c := div_pos hu_pos hrow_pos
  have huniq : ∀ x : ℝ, 0 < x →
      ((∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2) = btilde l) ↔ x = c) := by
    intro x hx
    rw [hsum x hx, hb_row]
    constructor
    · intro heq; exact eq_div_of_mul_eq hrow_pos.ne' (by linarith)
    · rintro rfl; exact mul_div_cancel₀ _ hrow_pos.ne'
  have hmult : alg1StepMult hN Z a btilde γ l T b = c := by
    rw [alg1StepMult_def, dite_eq_right (not_lt.mpr hl)]
    have hex : ∃ x : ℝ, 0 < x ∧ ∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2) = btilde l :=
      ⟨c, hc_pos, (huniq c hc_pos).mpr rfl⟩
    rw [dite_eq_left hex]
    exact (huniq hex.choose hex.choose_spec.1).mp hex.choose_spec.2
  refine ⟨hmult, ?_⟩
  rw [hmult]
  ext i j
  dsimp only [Matrix.of_apply]
  rw [ha_row i j]
  by_cases hij : (i, j) ∈ Z
  · simp only [ite_eq_left hij]
    split_ifs <;> simp
  · simp only [ite_eq_right hij, hT_zero i j hij, mul_zero, ite_self]

omit [Fintype ι] in
/-- **Subsection 5.2, Eqs. `(42)`--`(43)`**: a single soft row constraint
step of Algorithm 1 multiplies row `i ∉ I` by
`c_{1i} = (u_i / \sum_j t_{ij})^{\gamma_{1i}/(1+\gamma_{1i})}` and updates
`u_i \mapsto c_{1i}^{-1/\gamma_{1i}} u_i`. -/
theorem alg1_softRow_step {N N₁ : ℕ} (hN : N₁ ≤ N)
    {Z : Finset (ι × κ)} {a : Fin N → Matrix ι κ ℝ} {btilde γ : Fin N → ℝ}
    {l : Fin N} (hl : l.val < N₁) {i₀ : ι}
    (ha_row : ∀ i j, a l i j = if i = i₀ then 1 else 0) (hγ_pos : 0 < γ l)
    {T : Matrix ι κ ℝ} (hT_zero : ∀ i j, (i, j) ∉ Z → T i j = 0)
    (hrow_pos : 0 < ∑ j : κ, T i₀ j) {b : Fin N₁ → ℝ} (hb_pos : 0 < b ⟨l.val, hl⟩) :
    let c := (b ⟨l.val, hl⟩ / ∑ j : κ, T i₀ j) ^ (γ l / (1 + γ l))
    alg1StepMult hN Z a btilde γ l T b = c ∧
      (Matrix.of fun i j ↦
          if (i, j) ∈ Z then (alg1StepMult hN Z a btilde γ l T b) ^ (a l i j) * T i j else 0) =
        Matrix.of fun i j ↦ if i = i₀ then c * T i j else T i j := by
  classical
  intro c
  have hsum : ∀ x : ℝ, 0 < x →
      ∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2) = (∑ j : κ, T i₀ j) * x := by
    intro x _
    have h1 : (∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2)) =
        (∑ p ∈ Z with p.1 = i₀, T p.1 p.2) * x := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ha_row p.1 p.2]
      split_ifs <;> simp
    rw [h1, ← row_sum_eq_filter_Z hT_zero i₀]
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hb_pos hrow_pos) _
  have huniq : ∀ x : ℝ, 0 < x →
      (((∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2)) -
        b ⟨l.val, hl⟩ * x ^ (-1 / γ l) = 0) ↔ x = c) := by
    intro x hx
    rw [hsum x hx, sub_eq_zero]
    constructor
    · intro heq
      exact rpow_eq_div_rpow_of_pos hx hrow_pos hγ_pos (by linarith)
    · rintro rfl
      have h1 := eq_of_rpow_eq_div_rpow hc_pos hb_pos hrow_pos hγ_pos rfl
      linarith
  have hmult : alg1StepMult hN Z a btilde γ l T b = c := by
    rw [alg1StepMult_def, dite_eq_left hl]
    have hex : ∃ x : ℝ, 0 < x ∧
        (∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2)) -
          b ⟨l.val, hl⟩ * x ^ (-1 / γ l) = 0 := ⟨c, hc_pos, (huniq c hc_pos).mpr rfl⟩
    rw [dite_eq_left hex]
    exact (huniq hex.choose hex.choose_spec.1).mp hex.choose_spec.2
  refine ⟨hmult, ?_⟩
  rw [hmult]
  ext i j
  dsimp only [Matrix.of_apply]
  rw [ha_row i j]
  by_cases hij : (i, j) ∈ Z
  · simp only [ite_eq_left hij]
    split_ifs <;> simp
  · simp only [ite_eq_right hij, hT_zero i j hij, mul_zero, ite_self]

omit [Fintype κ] in
/-- **Subsection 5.2, Eqs. `(40)`--`(41)`**: a single hard column constraint
step of Algorithm 1 multiplies column `j ∈ J` by `c_{2j} = \tilde{v}_j / \sum_i t_{ij}` and leaves
all other variables unchanged. -/
theorem alg1_hardCol_step {N N₁ : ℕ} (hN : N₁ ≤ N)
    {Z : Finset (ι × κ)} {a : Fin N → Matrix ι κ ℝ} {btilde γ : Fin N → ℝ}
    {vtilde : κ → ℝ} {l : Fin N} (hl : N₁ ≤ l.val) {j₀ : κ}
    (ha_col : ∀ i j, a l i j = if j = j₀ then 1 else 0) (hb_col : btilde l = vtilde j₀)
    {T : Matrix ι κ ℝ} (hT_zero : ∀ i j, (i, j) ∉ Z → T i j = 0)
    (hcol_pos : 0 < ∑ i : ι, T i j₀) (hv_pos : 0 < vtilde j₀) (b : Fin N₁ → ℝ) :
    let c := vtilde j₀ / ∑ i : ι, T i j₀
    alg1StepMult hN Z a btilde γ l T b = c ∧
      (Matrix.of fun i j ↦
          if (i, j) ∈ Z then (alg1StepMult hN Z a btilde γ l T b) ^ (a l i j) * T i j else 0) =
        Matrix.of fun i j ↦ if j = j₀ then T i j * c else T i j := by
  classical
  intro c
  have hsum : ∀ x : ℝ, 0 < x →
      ∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2) = (∑ i : ι, T i j₀) * x := by
    intro x _
    have h1 : (∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2)) =
        (∑ p ∈ Z with p.2 = j₀, T p.1 p.2) * x := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ha_col p.1 p.2]
      split_ifs <;> simp
    rw [h1, ← col_sum_eq_filter_Z hT_zero j₀]
  have hc_pos : 0 < c := div_pos hv_pos hcol_pos
  have huniq : ∀ x : ℝ, 0 < x →
      ((∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2) = btilde l) ↔ x = c) := by
    intro x hx
    rw [hsum x hx, hb_col]
    constructor
    · intro heq; exact eq_div_of_mul_eq hcol_pos.ne' (by linarith)
    · rintro rfl; exact mul_div_cancel₀ _ hcol_pos.ne'
  have hmult : alg1StepMult hN Z a btilde γ l T b = c := by
    rw [alg1StepMult_def, dite_eq_right (not_lt.mpr hl)]
    have hex : ∃ x : ℝ, 0 < x ∧ ∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2) = btilde l :=
      ⟨c, hc_pos, (huniq c hc_pos).mpr rfl⟩
    rw [dite_eq_left hex]
    exact (huniq hex.choose hex.choose_spec.1).mp hex.choose_spec.2
  refine ⟨hmult, ?_⟩
  rw [hmult]
  ext i j
  dsimp only [Matrix.of_apply]
  rw [ha_col i j]
  by_cases hij : (i, j) ∈ Z
  · simp only [ite_eq_left hij]
    split_ifs <;> simp [mul_comm]
  · simp only [ite_eq_right hij, hT_zero i j hij, mul_zero, zero_mul, ite_self]

omit [Fintype κ] in
/-- **Subsection 5.2, Eqs. `(44)`--`(45)`**: a single soft column constraint
step of Algorithm 1 multiplies column `j ∉ J` by
`c_{2j} = (v_j / \sum_i t_{ij})^{\gamma_{2j}/(1+\gamma_{2j})}` and updates
`v_j \mapsto c_{2j}^{-1/\gamma_{2j}} v_j`. -/
theorem alg1_softCol_step {N N₁ : ℕ} (hN : N₁ ≤ N)
    {Z : Finset (ι × κ)} {a : Fin N → Matrix ι κ ℝ} {btilde γ : Fin N → ℝ}
    {l : Fin N} (hl : l.val < N₁) {j₀ : κ}
    (ha_col : ∀ i j, a l i j = if j = j₀ then 1 else 0) (hγ_pos : 0 < γ l)
    {T : Matrix ι κ ℝ} (hT_zero : ∀ i j, (i, j) ∉ Z → T i j = 0)
    (hcol_pos : 0 < ∑ i : ι, T i j₀) {b : Fin N₁ → ℝ} (hb_pos : 0 < b ⟨l.val, hl⟩) :
    let c := (b ⟨l.val, hl⟩ / ∑ i : ι, T i j₀) ^ (γ l / (1 + γ l))
    alg1StepMult hN Z a btilde γ l T b = c ∧
      (Matrix.of fun i j ↦
          if (i, j) ∈ Z then (alg1StepMult hN Z a btilde γ l T b) ^ (a l i j) * T i j else 0) =
        Matrix.of fun i j ↦ if j = j₀ then T i j * c else T i j := by
  classical
  intro c
  have hsum : ∀ x : ℝ, 0 < x →
      ∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2) = (∑ i : ι, T i j₀) * x := by
    intro x _
    have h1 : (∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2)) =
        (∑ p ∈ Z with p.2 = j₀, T p.1 p.2) * x := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ha_col p.1 p.2]
      split_ifs <;> simp
    rw [h1, ← col_sum_eq_filter_Z hT_zero j₀]
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hb_pos hcol_pos) _
  have huniq : ∀ x : ℝ, 0 < x →
      (((∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2)) -
        b ⟨l.val, hl⟩ * x ^ (-1 / γ l) = 0) ↔ x = c) := by
    intro x hx
    rw [hsum x hx, sub_eq_zero]
    constructor
    · intro heq
      exact rpow_eq_div_rpow_of_pos hx hcol_pos hγ_pos (by linarith)
    · rintro rfl
      have h1 := eq_of_rpow_eq_div_rpow hc_pos hb_pos hcol_pos hγ_pos rfl
      linarith
  have hmult : alg1StepMult hN Z a btilde γ l T b = c := by
    rw [alg1StepMult_def, dite_eq_left hl]
    have hex : ∃ x : ℝ, 0 < x ∧
        (∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * x ^ (a l p.1 p.2)) -
          b ⟨l.val, hl⟩ * x ^ (-1 / γ l) = 0 := ⟨c, hc_pos, (huniq c hc_pos).mpr rfl⟩
    rw [dite_eq_left hex]
    exact (huniq hex.choose hex.choose_spec.1).mp hex.choose_spec.2
  refine ⟨hmult, ?_⟩
  rw [hmult]
  ext i j
  dsimp only [Matrix.of_apply]
  rw [ha_col i j]
  by_cases hij : (i, j) ∈ Z
  · simp only [ite_eq_left hij]
    split_ifs <;> simp [mul_comm]
  · simp only [ite_eq_right hij, hT_zero i j hij, mul_zero, zero_mul, ite_self]

/-- Cumulative dual scaling pair `(d_1(k), d_2(k))` for **Algorithm 4**
(Eqs. `(32)`--`(37)`). -/
noncomputable def alg4DualSeq (K : Matrix ι κ ℝ) (utilde : ι → ℝ) (vtilde : κ → ℝ)
    (I : Finset ι) (J : Finset κ) (γ₁ : ι → ℝ) (γ₂ : κ → ℝ) : ℕ → (ι → ℝ) × (κ → ℝ)
  | 0 => (fun _ ↦ 1, fun _ ↦ 1)
  | k + 1 =>
    let d₂_prev := (alg4DualSeq K utilde vtilde I J γ₁ γ₂ k).2
    let d₁_curr : ι → ℝ := fun i ↦
      if i ∈ I then utilde i / ∑ j : κ, K i j * d₂_prev j
      else (utilde i / ∑ j : κ, K i j * d₂_prev j) ^ (γ₁ i / (1 + γ₁ i))
    let d₂_curr : κ → ℝ := fun j ↦
      if j ∈ J then vtilde j / ∑ i : ι, d₁_curr i * K i j
      else (vtilde j / ∑ i : ι, d₁_curr i * K i j) ^ (γ₂ j / (1 + γ₂ j))
    (d₁_curr, d₂_curr)

/-- Cumulative row scaling vector `d_{1i}(k)` for **Algorithm 4** (Eqs. `(32)`, `(35)`--`(36)`). -/
noncomputable def alg4RowDualSeq (K : Matrix ι κ ℝ) (utilde : ι → ℝ) (vtilde : κ → ℝ)
    (I : Finset ι) (J : Finset κ) (γ₁ : ι → ℝ) (γ₂ : κ → ℝ) (k : ℕ) : ι → ℝ :=
  (alg4DualSeq K utilde vtilde I J γ₁ γ₂ k).1

/-- Cumulative column scaling vector `d_{2j}(k)` for **Algorithm 4**
(Eqs. `(33)`, `(36)`--`(37)`). -/
noncomputable def alg4ColDualSeq (K : Matrix ι κ ℝ) (utilde : ι → ℝ) (vtilde : κ → ℝ)
    (I : Finset ι) (J : Finset κ) (γ₁ : ι → ℝ) (γ₂ : κ → ℝ) (k : ℕ) : κ → ℝ :=
  (alg4DualSeq K utilde vtilde I J γ₁ γ₂ k).2

/-- Primal transport plan sequence `T(k)` generated by **Algorithm 4** (Eq. `(37)`):
`T(k)_{ij} = d_{1i}(k) K_{ij} d_{2j}(k)` on `Z` and `0` outside `Z`. -/
noncomputable def alg4PlanSeq (Z : Finset (ι × κ)) (K : Matrix ι κ ℝ)
    (utilde : ι → ℝ) (vtilde : κ → ℝ) (I : Finset ι) (J : Finset κ)
    (γ₁ : ι → ℝ) (γ₂ : κ → ℝ) (k : ℕ) : Matrix ι κ ℝ :=
  let d₁ := alg4RowDualSeq K utilde vtilde I J γ₁ γ₂ k
  let d₂ := alg4ColDualSeq K utilde vtilde I J γ₁ γ₂ k
  Matrix.of fun i j ↦ if (i, j) ∈ Z then d₁ i * K i j * d₂ j else 0

/-- Exact equivalence between **Algorithm 4** and **Algorithm 3** (`arxiv.tex` Eqs. `(32)`--`(37)`):
at every iteration `k ≥ 0`, `alg4PlanSeq` equals `(alg3Seq ... k).1`, and the relaxed marginals
satisfy `u_i(k) = d_{1i}(k)^{-1/\gamma_{1i}} \tilde{u}_i` (`i ∉ I`) and
`v_j(k) = d_{2j}(k)^{-1/\gamma_{2j}} \tilde{v}_j` (`j ∉ J`). -/
theorem alg4PlanSeq_eq_alg3Seq {Z : Finset (ι × κ)} {K : Matrix ι κ ℝ}
    (hK : ∀ p ∈ Z, 0 < K p.1 p.2) (hK_zero : ∀ i j, (i, j) ∉ Z → K i j = 0)
    {utilde : ι → ℝ} {vtilde : κ → ℝ} (hutilde_pos : ∀ i : ι, 0 < utilde i)
    (hvtilde_pos : ∀ j : κ, 0 < vtilde j)
    {I : Finset ι} {J : Finset κ} {γ₁ : ι → ℝ} {γ₂ : κ → ℝ}
    (hγ₁_pos : ∀ i ∉ I, 0 < γ₁ i) (hγ₂_pos : ∀ j ∉ J, 0 < γ₂ j)
    (hZ_ne : HasNonemptyRowsCols Z) :
    ∀ k : ℕ,
      (∀ i : ι, 0 < alg4RowDualSeq K utilde vtilde I J γ₁ γ₂ k i) ∧
      (∀ j : κ, 0 < alg4ColDualSeq K utilde vtilde I J γ₁ γ₂ k j) ∧
      alg4PlanSeq Z K utilde vtilde I J γ₁ γ₂ k = (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1 ∧
      (∀ i ∉ I, (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1 i =
        (alg4RowDualSeq K utilde vtilde I J γ₁ γ₂ k i) ^ (-1 / γ₁ i) * utilde i) ∧
      (∀ j ∉ J, (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.2 j =
        (alg4ColDualSeq K utilde vtilde I J γ₁ γ₂ k j) ^ (-1 / γ₂ j) * vtilde j) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_, fun i _ ↦ ?_, fun j _ ↦ ?_⟩
    · ext i j
      dsimp only [alg4PlanSeq, alg4RowDualSeq, alg4ColDualSeq, alg4DualSeq, alg3Seq,
        Matrix.of_apply]
      split_ifs <;> simp
    · simp [alg3Seq, alg4RowDualSeq, alg4DualSeq]
    · simp [alg3Seq, alg4ColDualSeq, alg4DualSeq]
  | succ k ih =>
    obtain ⟨hd₁_prev, hd₂_prev, hT_eq, hu_eq, hv_eq⟩ := ih
    let d₁_k := alg4RowDualSeq K utilde vtilde I J γ₁ γ₂ k
    let d₂_k := alg4ColDualSeq K utilde vtilde I J γ₁ γ₂ k
    let d₁_next := alg4RowDualSeq K utilde vtilde I J γ₁ γ₂ (k + 1)
    let d₂_next := alg4ColDualSeq K utilde vtilde I J γ₁ γ₂ (k + 1)
    have hrow_k : ∀ i : ι,
        ∑ j : κ, (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1 i j =
          d₁_k i * ∑ j : κ, K i j * d₂_k j := by
      intro i
      rw [← hT_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [alg4PlanSeq, Matrix.of_apply]
      by_cases hij : (i, j) ∈ Z
      · simp only [ite_eq_left hij]; ring
      · simp only [ite_eq_right hij, hK_zero i j hij]; ring
    have hrow_K_pos : ∀ i : ι, 0 < ∑ j : κ, K i j * d₂_k j := by
      intro i
      obtain ⟨j₀, hj₀⟩ := hZ_ne.1 i
      exact Finset.sum_pos'
        (fun j _ ↦ by
          by_cases hij : (i, j) ∈ Z
          · exact mul_nonneg (hK (i, j) hij).le (hd₂_prev j).le
          · rw [hK_zero i j hij, zero_mul])
        ⟨j₀, Finset.mem_univ _, mul_pos (hK (i, j₀) hj₀) (hd₂_prev j₀)⟩
    have hc₁_rel : ∀ i : ι,
        alg3RowMult utilde I γ₁ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
          (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1 i * d₁_k i = d₁_next i := by
      intro i
      dsimp only [alg3RowMult, d₁_next, alg4RowDualSeq, alg4DualSeq]
      rw [hrow_k i]
      by_cases hi : i ∈ I
      · simp only [ite_eq_left hi]
        calc (utilde i / (d₁_k i * ∑ j : κ, K i j * d₂_k j)) * d₁_k i
            = (utilde i / ∑ j : κ, K i j * d₂_k j) * (d₁_k i / d₁_k i) := by ring
          _ = utilde i / ∑ j : κ, K i j * d₂_k j := by
              rw [div_self (hd₁_prev i).ne', mul_one]
      · simp only [ite_eq_right hi]
        rw [hu_eq i hi]
        have hd₁_pos := hd₁_prev i
        have hS_pos := hrow_K_pos i
        have hu_pos := hutilde_pos i
        have hγ_pos := hγ₁_pos i hi
        have h1γ : 0 < 1 + γ₁ i := by linarith
        have hratio : ((d₁_k i) ^ (-1 / γ₁ i) * utilde i) / (d₁_k i * ∑ j : κ, K i j * d₂_k j) =
            (d₁_k i) ^ (-((1 + γ₁ i) / γ₁ i)) * (utilde i / ∑ j : κ, K i j * d₂_k j) := by
          have hexp : (-1 / γ₁ i) - 1 = -((1 + γ₁ i) / γ₁ i) := by field_simp; ring
          calc ((d₁_k i) ^ (-1 / γ₁ i) * utilde i) / (d₁_k i * ∑ j : κ, K i j * d₂_k j)
              = ((d₁_k i) ^ (-1 / γ₁ i) / d₁_k i) * (utilde i / ∑ j : κ, K i j * d₂_k j) := by ring
            _ = (d₁_k i) ^ ((-1 / γ₁ i) - 1) * (utilde i / ∑ j : κ, K i j * d₂_k j) := by
                rw [← Real.rpow_sub_one hd₁_pos.ne']
            _ = (d₁_k i) ^ (-((1 + γ₁ i) / γ₁ i)) * (utilde i / ∑ j : κ, K i j * d₂_k j) := by
                rw [hexp]
        rw [hratio, Real.mul_rpow (Real.rpow_nonneg hd₁_pos.le _) (div_nonneg hu_pos.le hS_pos.le),
          ← Real.rpow_mul hd₁_pos.le]
        have hexp2 : -((1 + γ₁ i) / γ₁ i) * (γ₁ i / (1 + γ₁ i)) = -1 := by field_simp
        rw [hexp2, Real.rpow_neg_one]
        calc (d₁_k i)⁻¹ * (utilde i / ∑ j : κ, K i j * d₂_k j) ^ (γ₁ i / (1 + γ₁ i)) * d₁_k i
            = ((d₁_k i)⁻¹ * d₁_k i) *
                (utilde i / ∑ j : κ, K i j * d₂_k j) ^ (γ₁ i / (1 + γ₁ i)) := by ring
          _ = (utilde i / ∑ j : κ, K i j * d₂_k j) ^ (γ₁ i / (1 + γ₁ i)) := by
              rw [inv_mul_cancel₀ hd₁_pos.ne', one_mul]
    have hd₁_next_pos : ∀ i : ι, 0 < d₁_next i := by
      intro i
      dsimp only [d₁_next, alg4RowDualSeq, alg4DualSeq]
      split_ifs with hi
      · exact div_pos (hutilde_pos i) (hrow_K_pos i)
      · exact Real.rpow_pos_of_pos (div_pos (hutilde_pos i) (hrow_K_pos i)) _
    have hcol_k : ∀ j : κ,
        ∑ i : ι, alg3RowMult utilde I γ₁ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
            (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1 i *
          (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1 i j =
        (∑ i : ι, d₁_next i * K i j) * d₂_k j := by
      intro j
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hT_k_ij : (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1 i j = d₁_k i * K i j * d₂_k j := by
        rw [← hT_eq]
        dsimp only [alg4PlanSeq, Matrix.of_apply]
        by_cases hij : (i, j) ∈ Z
        · simp only [d₁_k, d₂_k, ite_eq_left hij]
        · simp only [ite_eq_right hij, hK_zero i j hij]; ring
      rw [hT_k_ij]
      calc alg3RowMult utilde I γ₁ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
            (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1 i * (d₁_k i * K i j * d₂_k j)
          = (alg3RowMult utilde I γ₁ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
              (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1 i * d₁_k i) * K i j * d₂_k j := by
            ring
        _ = d₁_next i * K i j * d₂_k j := by rw [hc₁_rel i]
    have hcol_K_pos : ∀ j : κ, 0 < ∑ i : ι, d₁_next i * K i j := by
      intro j
      obtain ⟨i₀, hi₀⟩ := hZ_ne.2 j
      exact Finset.sum_pos'
        (fun i _ ↦ by
          by_cases hij : (i, j) ∈ Z
          · exact mul_nonneg (hd₁_next_pos i).le (hK (i, j) hij).le
          · rw [hK_zero i j hij, mul_zero])
        ⟨i₀, Finset.mem_univ _, mul_pos (hd₁_next_pos i₀) (hK (i₀, j) hi₀)⟩
    have hc₂_rel : ∀ j : κ,
        alg3ColMult vtilde J γ₂ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
          (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.2
          (alg3RowMult utilde I γ₁ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
            (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1) j * d₂_k j = d₂_next j := by
      intro j
      dsimp only [alg3ColMult, d₂_next, alg4ColDualSeq, alg4DualSeq]
      rw [hcol_k j]
      by_cases hj : j ∈ J
      · simp only [ite_eq_left hj]
        calc (vtilde j / ((∑ i : ι, d₁_next i * K i j) * d₂_k j)) * d₂_k j
            = (vtilde j / ∑ i : ι, d₁_next i * K i j) * (d₂_k j / d₂_k j) := by ring
          _ = vtilde j / ∑ i : ι, d₁_next i * K i j := by
              rw [div_self (hd₂_prev j).ne', mul_one]
      · simp only [ite_eq_right hj]
        rw [hv_eq j hj]
        have hd₂_pos := hd₂_prev j
        have hS_pos := hcol_K_pos j
        have hv_pos := hvtilde_pos j
        have hγ_pos := hγ₂_pos j hj
        have h1γ : 0 < 1 + γ₂ j := by linarith
        have hratio :
            ((d₂_k j) ^ (-1 / γ₂ j) * vtilde j) / ((∑ i : ι, d₁_next i * K i j) * d₂_k j) =
            (d₂_k j) ^ (-((1 + γ₂ j) / γ₂ j)) * (vtilde j / ∑ i : ι, d₁_next i * K i j) := by
          have hexp : (-1 / γ₂ j) - 1 = -((1 + γ₂ j) / γ₂ j) := by field_simp; ring
          calc ((d₂_k j) ^ (-1 / γ₂ j) * vtilde j) / ((∑ i : ι, d₁_next i * K i j) * d₂_k j)
              = ((d₂_k j) ^ (-1 / γ₂ j) / d₂_k j) *
                  (vtilde j / ∑ i : ι, d₁_next i * K i j) := by ring
            _ = (d₂_k j) ^ ((-1 / γ₂ j) - 1) * (vtilde j / ∑ i : ι, d₁_next i * K i j) := by
                rw [← Real.rpow_sub_one hd₂_pos.ne']
            _ = (d₂_k j) ^ (-((1 + γ₂ j) / γ₂ j)) * (vtilde j / ∑ i : ι, d₁_next i * K i j) := by
                rw [hexp]
        rw [hratio, Real.mul_rpow (Real.rpow_nonneg hd₂_pos.le _) (div_nonneg hv_pos.le hS_pos.le),
          ← Real.rpow_mul hd₂_pos.le]
        have hexp2 : -((1 + γ₂ j) / γ₂ j) * (γ₂ j / (1 + γ₂ j)) = -1 := by field_simp
        rw [hexp2, Real.rpow_neg_one]
        calc (d₂_k j)⁻¹ * (vtilde j / ∑ i : ι, d₁_next i * K i j) ^ (γ₂ j / (1 + γ₂ j)) * d₂_k j
            = ((d₂_k j)⁻¹ * d₂_k j) *
                (vtilde j / ∑ i : ι, d₁_next i * K i j) ^ (γ₂ j / (1 + γ₂ j)) := by ring
          _ = (vtilde j / ∑ i : ι, d₁_next i * K i j) ^ (γ₂ j / (1 + γ₂ j)) := by
              rw [inv_mul_cancel₀ hd₂_pos.ne', one_mul]
    have hd₂_next_pos : ∀ j : κ, 0 < d₂_next j := by
      intro j
      dsimp only [d₂_next, alg4ColDualSeq, alg4DualSeq]
      split_ifs with hj
      · exact div_pos (hvtilde_pos j) (hcol_K_pos j)
      · exact Real.rpow_pos_of_pos (div_pos (hvtilde_pos j) (hcol_K_pos j)) _
    refine ⟨hd₁_next_pos, hd₂_next_pos, ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · ext i j
      dsimp only [alg4PlanSeq, alg3Seq, Matrix.of_apply]
      by_cases hij : (i, j) ∈ Z
      · simp only [ite_eq_left hij]
        have hprev_ij :
            (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1 i j = d₁_k i * K i j * d₂_k j := by
          have h1 := congrFun (congrFun hT_eq i) j
          simpa [alg4PlanSeq, hij] using h1.symm
        rw [hprev_ij]
        calc d₁_next i * K i j * d₂_next j
            = (alg3RowMult utilde I γ₁ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
                  (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1 i * d₁_k i) * K i j *
                (alg3ColMult vtilde J γ₂ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
                  (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.2
                  (alg3RowMult utilde I γ₁ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
                    (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1) j * d₂_k j) := by
              rw [hc₁_rel i, hc₂_rel j]
          _ = alg3RowMult utilde I γ₁ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
                (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1 i *
              (d₁_k i * K i j * d₂_k j) *
              alg3ColMult vtilde J γ₂ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
                (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.2
                (alg3RowMult utilde I γ₁ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
                  (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1) j := by ring
      · simp only [ite_eq_right hij]
    · dsimp only [alg3Seq]
      simp only [ite_eq_right hi]
      change _ = d₁_next i ^ (-1 / γ₁ i) * utilde i
      rw [hu_eq i hi, ← hc₁_rel i]
      set c₁ := alg3RowMult utilde I γ₁ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
        (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1 i
      have hc₁_pos : 0 < c₁ := by
        have hpos := hc₁_rel i ▸ hd₁_next_pos i
        exact pos_of_mul_pos_left hpos (hd₁_prev i).le
      rw [Real.mul_rpow hc₁_pos.le (hd₁_prev i).le]
      ring
    · dsimp only [alg3Seq]
      simp only [ite_eq_right hj]
      change _ = d₂_next j ^ (-1 / γ₂ j) * vtilde j
      rw [hv_eq j hj, ← hc₂_rel j]
      set c₂ := alg3ColMult vtilde J γ₂ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
        (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.2
        (alg3RowMult utilde I γ₁ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
          (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1) j
      have hc₂_pos : 0 < c₂ := by
        have hpos := hc₂_rel j ▸ hd₂_next_pos j
        exact pos_of_mul_pos_left hpos (hd₂_prev j).le
      rw [Real.mul_rpow hc₂_pos.le (hd₂_prev j).le]
      ring

/-- Bridge to `TauCeti`'s `Matrix.IsDiagonalScaling`: when `Z = Finset.univ`, every iterate of
**Algorithm 4** (`alg4PlanSeq`) is a diagonal scaling of `K`. -/
theorem alg4PlanSeq_isDiagonalScaling {K : Matrix ι κ ℝ}
    (hK : ∀ p ∈ (Finset.univ : Finset (ι × κ)), 0 < K p.1 p.2)
    {utilde : ι → ℝ} {vtilde : κ → ℝ} (hutilde_pos : ∀ i : ι, 0 < utilde i)
    (hvtilde_pos : ∀ j : κ, 0 < vtilde j)
    {I : Finset ι} {J : Finset κ} {γ₁ : ι → ℝ} {γ₂ : κ → ℝ}
    (hγ₁_pos : ∀ i ∉ I, 0 < γ₁ i) (hγ₂_pos : ∀ j ∉ J, 0 < γ₂ j)
    [Nonempty ι] [Nonempty κ] (k : ℕ) :
    Matrix.IsDiagonalScaling (alg4PlanSeq Finset.univ K utilde vtilde I J γ₁ γ₂ k) K
      (alg4RowDualSeq K utilde vtilde I J γ₁ γ₂ k)
      (alg4ColDualSeq K utilde vtilde I J γ₁ γ₂ k) := by
  have hZ_ne : HasNonemptyRowsCols (Finset.univ : Finset (ι × κ)) :=
    ⟨fun i ↦ ⟨Classical.arbitrary κ, Finset.mem_univ _⟩,
     fun j ↦ ⟨Classical.arbitrary ι, Finset.mem_univ _⟩⟩
  have h := alg4PlanSeq_eq_alg3Seq hK (fun _ _ h ↦ absurd (Finset.mem_univ _) h)
    hutilde_pos hvtilde_pos hγ₁_pos hγ₂_pos hZ_ne k
  rw [Matrix.isDiagonalScaling_def]
  intro i j
  simp [alg4PlanSeq]

end Algorithms3And4

end Papers.arxiv_2606_26739
