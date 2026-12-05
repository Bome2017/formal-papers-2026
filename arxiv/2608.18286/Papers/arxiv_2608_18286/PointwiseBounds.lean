module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Nik Stopar,
   Wolfgang Trutschnig, "How far are $d$-dimensional copulas with uniform $(d-1)$-marginals from
   (total) independence?", arXiv:2608.18286, https://arxiv.org/abs/2608.18286, DOI:
   https://doi.org/10.1016/j.spl.2026.110948. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18286.Defs

/-!
# Pointwise Sharp Submarginal Copula Bounds `S_d` and `T_d`

This module formalizes Proposition 3.5 (`\label{prop:dinf}`) of Kokol Bukovšek, Stopar, and
Trutschnig (`arXiv:2608.18286`) on the canonical carrier `ProbabilityTheory.MultivariateCopula d`:

* The subset-complement product weights `subsetComplementProd` and the pointwise lower and upper
  bounds `lowerSubmarginalBound` ($S_d$) and `upperSubmarginalBound` ($T_d$) for copulas in
  $\mathcal{C}_d^{\Pi_{d-1}}$.
* Pointwise inequalities $S_d(\mathbf{u}) \le A(\mathbf{u}) \le T_d(\mathbf{u})$ for every
  $A \in \mathcal{C}_d^{\Pi_{d-1}}$ (`lowerSubmarginalBound_le_of_hasUniformSubmarginals`,
  `le_upperSubmarginalBound_of_hasUniformSubmarginals`).
* Sharpness (pointwise attainment) for every $d = m + 1 \ge 2$ via explicit multilinear tent
  extensions (`exists_copula_eq_lowerSubmarginalBound`,
  `exists_copula_eq_upperSubmarginalBound`).

## Main declarations

* `Papers.arxiv_2608_18286.subsetComplementProd`,
  `Papers.arxiv_2608_18286.lowerSubmarginalBound`,
  `Papers.arxiv_2608_18286.upperSubmarginalBound`: subset weights and pointwise bounds $S_d, T_d$.
* `Papers.arxiv_2608_18286.lowerSubmarginalBound_le_of_hasUniformSubmarginals`,
  `Papers.arxiv_2608_18286.le_upperSubmarginalBound_of_hasUniformSubmarginals`: pointwise lower
  and upper bounds on $\mathcal{C}_{m+1}^{\Pi_m}$.
* `Papers.arxiv_2608_18286.exists_copula_eq_lowerSubmarginalBound`,
  `Papers.arxiv_2608_18286.exists_copula_eq_upperSubmarginalBound`: pointwise attainment for
  every $d \ge 2$.

## Source correspondence

* Section 3 (`\label{prop:dinf}` in `manuscript.tex`,
  lines 361–435).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2608_18286

/-! ### 1. Subset Complement Weights and Pointwise Bounds `S_d` and `T_d` -/

/-- The subset-complement product weight
$\prod_{j \in J} (1 - u_j) \prod_{j \notin J} u_j$ for `J : Finset (Fin d)` and
`u : Fin d → unitInterval`. -/
def subsetComplementProd {d : ℕ} (u : Fin d → unitInterval) (J : Finset (Fin d)) : ℝ :=
  (∏ j ∈ J, (1 - (u j : ℝ))) * ∏ j ∈ Finset.univ \ J, (u j : ℝ)

/-- Definitional unfolding of `subsetComplementProd`. -/
theorem subsetComplementProd_def {d : ℕ} (u : Fin d → unitInterval) (J : Finset (Fin d)) :
    subsetComplementProd u J =
      (∏ j ∈ J, (1 - (u j : ℝ))) * ∏ j ∈ Finset.univ \ J, (u j : ℝ) := (rfl)

/-- Nonnegativity of `subsetComplementProd`. -/
theorem subsetComplementProd_nonneg {d : ℕ} (u : Fin d → unitInterval) (J : Finset (Fin d)) :
    0 ≤ subsetComplementProd u J :=
  mul_nonneg (Finset.prod_nonneg fun j _ ↦ unitInterval.one_sub_nonneg (u j))
    (Finset.prod_nonneg fun j _ ↦ unitInterval.nonneg (u j))

/-- Pointwise lower bound
$S_d(\mathbf{u}) = \Pi_d(\mathbf{u}) -
\min_{J \subseteq [d],\, |J|\text{ even}} \prod_{j \in J} (1 - u_j) \prod_{j \notin J} u_j$
for `d`-dimensional copulas with uniform `(d - 1)`-marginals. -/
def lowerSubmarginalBound (d : ℕ) (u : Fin d → unitInterval) : ℝ :=
  MultivariateCopula.indep d u -
    ((Finset.univ.powerset.filter (fun J : Finset (Fin d) ↦ Even J.card)).inf'
      ⟨∅, by simp⟩ (subsetComplementProd u))

/-- Pointwise upper bound
$T_d(\mathbf{u}) = \Pi_d(\mathbf{u}) +
\min_{J \subseteq [d],\, |J|\text{ odd}} \prod_{j \in J} (1 - u_j) \prod_{j \notin J} u_j$
for `d`-dimensional copulas with uniform `(d - 1)`-marginals (equal to `1` when `d = 0`). -/
def upperSubmarginalBound (d : ℕ) (u : Fin d → unitInterval) : ℝ :=
  match d with
  | 0 => 1
  | m + 1 =>
    MultivariateCopula.indep (m + 1) u +
      ((Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Odd J.card)).inf'
        ⟨{(0 : Fin (m + 1))}, by simp⟩ (subsetComplementProd u))

/-- Definitional unfolding of `lowerSubmarginalBound`. -/
theorem lowerSubmarginalBound_def (d : ℕ) (u : Fin d → unitInterval) :
    lowerSubmarginalBound d u =
      MultivariateCopula.indep d u -
        ((Finset.univ.powerset.filter (fun J : Finset (Fin d) ↦ Even J.card)).inf'
          ⟨∅, by simp⟩ (subsetComplementProd u)) := (rfl)

/-- Definitional unfolding of `upperSubmarginalBound` in positive dimension `m + 1`. -/
theorem upperSubmarginalBound_succ_def (m : ℕ) (u : Fin (m + 1) → unitInterval) :
    upperSubmarginalBound (m + 1) u =
      MultivariateCopula.indep (m + 1) u +
        ((Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Odd J.card)).inf'
          ⟨{(0 : Fin (m + 1))}, by simp⟩ (subsetComplementProd u)) := (rfl)

/-- `lowerSubmarginalBound d u` never exceeds the independence copula `indep d u`. -/
theorem lowerSubmarginalBound_le_indep (d : ℕ) (u : Fin d → unitInterval) :
    lowerSubmarginalBound d u ≤ MultivariateCopula.indep d u := by
  rw [lowerSubmarginalBound_def]
  have hnonneg :
      0 ≤ (Finset.univ.powerset.filter (fun J : Finset (Fin d) ↦ Even J.card)).inf'
        ⟨∅, by simp⟩ (subsetComplementProd u) :=
    (Finset.le_inf'_iff _ _).mpr fun J _ ↦ subsetComplementProd_nonneg u J
  linarith

/-- `upperSubmarginalBound d u` is always at least the independence copula `indep d u`. -/
theorem indep_le_upperSubmarginalBound (d : ℕ) (u : Fin d → unitInterval) :
    MultivariateCopula.indep d u ≤ upperSubmarginalBound d u := by
  cases d with
  | zero => simp [upperSubmarginalBound, MultivariateCopula.indep_apply]
  | succ m =>
    rw [upperSubmarginalBound_succ_def]
    have hnonneg :
        0 ≤ (Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Odd J.card)).inf'
          ⟨{(0 : Fin (m + 1))}, by simp⟩ (subsetComplementProd u) :=
      (Finset.le_inf'_iff _ _).mpr fun J _ ↦ subsetComplementProd_nonneg u J
    linarith

/-- Groundedness of `lowerSubmarginalBound`: if any coordinate `u j = 0`, then
`lowerSubmarginalBound d u = 0`. -/
theorem lowerSubmarginalBound_eq_zero_of_apply_eq_zero {d : ℕ}
    {u : Fin d → unitInterval} {j : Fin d} (hj : u j = 0) :
    lowerSubmarginalBound d u = 0 := by
  rw [lowerSubmarginalBound_def]
  have hind := (MultivariateCopula.indep d).map_eq_zero_of_apply_eq_zero hj
  have h0 : subsetComplementProd u ∅ = 0 := by
    rw [subsetComplementProd_def]; simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hinf_le := (Finset.inf'_le (subsetComplementProd u)
    (by simp : (∅ : Finset (Fin d)) ∈
      Finset.univ.powerset.filter (fun J : Finset (Fin d) ↦ Even J.card))).trans_eq h0
  have hinf_ge :
      0 ≤ (Finset.univ.powerset.filter (fun J : Finset (Fin d) ↦ Even J.card)).inf'
        ⟨∅, by simp⟩ (subsetComplementProd u) :=
    (Finset.le_inf'_iff _ _).mpr fun J _ ↦ subsetComplementProd_nonneg u J
  linarith

/-- Groundedness of `upperSubmarginalBound` in dimensions `m + 1 ≥ 2` (`1 ≤ m`): if any
coordinate `u j = 0`, then `upperSubmarginalBound (m + 1) u = 0`. -/
theorem upperSubmarginalBound_eq_zero_of_apply_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {u : Fin (m + 1) → unitInterval} {j : Fin (m + 1)} (hj : u j = 0) :
    upperSubmarginalBound (m + 1) u = 0 := by
  rw [upperSubmarginalBound_succ_def]
  have hind := (MultivariateCopula.indep (m + 1)).map_eq_zero_of_apply_eq_zero hj
  obtain ⟨j', hj'⟩ : ∃ j' : Fin (m + 1), j' ≠ j := by
    rcases eq_or_ne j 0 with rfl | hne
    · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    · exact ⟨0, hne.symm⟩
  have h0 : subsetComplementProd u {j'} = 0 := by
    rw [subsetComplementProd_def]
    exact mul_eq_zero_of_right _
      (Finset.prod_eq_zero (by simp [hj'.symm] : j ∈ Finset.univ \ ({j'} : Finset (Fin (m + 1))))
        (by simp [hj]))
  have hinf_le := (Finset.inf'_le (subsetComplementProd u)
    (by simp : ({j'} : Finset (Fin (m + 1))) ∈
      Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Odd J.card))).trans_eq h0
  have hinf_ge :
      0 ≤ (Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Odd J.card)).inf'
        ⟨{(0 : Fin (m + 1))}, by simp⟩ (subsetComplementProd u) :=
    (Finset.le_inf'_iff _ _).mpr fun J _ ↦ subsetComplementProd_nonneg u J
  linarith

/-! ### 2. Pointwise Bounds and Sharpness for `HasUniformSubmarginals` -/

private def cornerLower {d : ℕ} (u : Fin d → unitInterval) (J : Finset (Fin d)) :
    Fin d → unitInterval :=
  fun j ↦ if j ∈ J then u j else 0

private def cornerUpper {d : ℕ} (u : Fin d → unitInterval) (J : Finset (Fin d)) :
    Fin d → unitInterval :=
  fun j ↦ if j ∈ J then 1 else u j

private lemma cornerLower_le_cornerUpper {d : ℕ} (u : Fin d → unitInterval) (J : Finset (Fin d)) :
    cornerLower u J ≤ cornerUpper u J := by
  intro j; by_cases hj : j ∈ J
  · simp only [cornerLower, cornerUpper, hj, ↓reduceIte]; exact unitInterval.le_one (u j)
  · simp only [cornerLower, cornerUpper, hj, ↓reduceIte]; exact unitInterval.nonneg (u j)

private lemma boxVertex_corner_self {d : ℕ} (u : Fin d → unitInterval) (J : Finset (Fin d)) :
    boxVertex (cornerLower u J) (cornerUpper u J) J = u := by
  ext j; by_cases hj : j ∈ J <;> simp [boxVertex_apply, cornerLower, cornerUpper, hj]

private lemma hyperrectVol_indep_corner {d : ℕ} (u : Fin d → unitInterval) (J : Finset (Fin d)) :
    hyperrectVol (MultivariateCopula.indep d) (cornerLower u J) (cornerUpper u J) =
      subsetComplementProd u J := by
  rw [MultivariateCopula.hyperrectVol_indep, subsetComplementProd_def,
    ← Finset.prod_sdiff (s₁ := J) (s₂ := Finset.univ) (Finset.subset_univ J)
      (f := fun j : Fin d ↦ ((cornerUpper u J j : ℝ) - cornerLower u J j)), mul_comm]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun j hj ↦ by simp [cornerLower, cornerUpper, hj])
    (Finset.prod_congr rfl fun j hj ↦ by
      rw [Finset.mem_sdiff] at hj; simp [cornerLower, cornerUpper, hj.2])

private lemma hyperrectVol_eq_of_hasUniformSubmarginals {m : ℕ}
    {A : MultivariateCopula (m + 1)} (hA : HasUniformSubmarginals A)
    (u : Fin (m + 1) → unitInterval) (J : Finset (Fin (m + 1))) :
    hyperrectVol A (cornerLower u J) (cornerUpper u J) =
      subsetComplementProd u J +
        (-1 : ℝ) ^ J.card * (A u - MultivariateCopula.indep (m + 1) u) := by
  have hdiff :
      hyperrectVol A (cornerLower u J) (cornerUpper u J) -
        hyperrectVol (MultivariateCopula.indep (m + 1)) (cornerLower u J) (cornerUpper u J) =
      (-1 : ℝ) ^ J.card * (A u - MultivariateCopula.indep (m + 1) u) := by
    simp only [hyperrectVol_def, ← Finset.sum_sub_distrib, ← mul_sub]
    refine (Finset.sum_eq_single J (fun S _ hSJ ↦ ?_)
      (fun hJ ↦ (hJ (Finset.mem_univ J)).elim)).trans ?_
    · have hne : ∃ j : Fin (m + 1), (j ∈ S ∧ j ∉ J) ∨ (j ∉ S ∧ j ∈ J) := by
        by_contra hall; push Not at hall; apply hSJ; ext j
        exact ⟨(hall j).1, fun hjJ ↦ by_contra fun hjS ↦ (hall j).2 hjS hjJ⟩
      obtain ⟨j, ⟨hjS, hjJ⟩ | ⟨hjS, hjJ⟩⟩ := hne
      · have hv0 : boxVertex (cornerLower u J) (cornerUpper u J) S j = 0 := by
          simp [boxVertex_apply, cornerLower, hjS, hjJ]
        rw [A.map_eq_zero_of_apply_eq_zero hv0,
          (MultivariateCopula.indep (m + 1)).map_eq_zero_of_apply_eq_zero hv0, sub_self, mul_zero]
      · have hv1 : boxVertex (cornerLower u J) (cornerUpper u J) S j = 1 := by
          simp [boxVertex_apply, cornerUpper, hjS, hjJ]
        let w : Fin m → unitInterval :=
          fun i ↦ boxVertex (cornerLower u J) (cornerUpper u J) S (j.succAbove i)
        have hins : Fin.insertNth j 1 w = boxVertex (cornerLower u J) (cornerUpper u J) S := by
          ext k; refine Fin.succAboveCases j ?_ ?_ k
          · rw [Fin.insertNth_apply_same, hv1]
          · intro i; simp [w]
        rw [← hins, (hasUniformSubmarginals_iff_apply A).mp hA j w,
          (hasUniformSubmarginals_iff_apply (MultivariateCopula.indep (m + 1))).mp
            (hasUniformSubmarginals_indep m) j w, sub_self, mul_zero]
    · rw [boxVertex_corner_self]
  rw [← hyperrectVol_indep_corner u J]; linarith

/-- Pointwise lower bound $S_{m+1}(\mathbf{u}) \le A(\mathbf{u})$ for every copula
`A : MultivariateCopula (m + 1)` with uniform `m`-marginals. -/
theorem lowerSubmarginalBound_le_of_hasUniformSubmarginals {m : ℕ}
    {A : MultivariateCopula (m + 1)} (hA : HasUniformSubmarginals A)
    (u : Fin (m + 1) → unitInterval) :
    lowerSubmarginalBound (m + 1) u ≤ A u := by
  rw [lowerSubmarginalBound_def]
  have hle :
      MultivariateCopula.indep (m + 1) u - A u ≤
        (Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Even J.card)).inf'
          ⟨∅, by simp⟩ (subsetComplementProd u) := by
    refine (Finset.le_inf'_iff _ _).mpr fun J hJ ↦ ?_
    have hvol := A.hyperrectVol_nonneg (cornerLower_le_cornerUpper u J)
    rw [hyperrectVol_eq_of_hasUniformSubmarginals hA u J,
      (Finset.mem_filter.mp hJ).2.neg_one_pow, one_mul] at hvol
    linarith
  linarith

/-- Pointwise upper bound $A(\mathbf{u}) \le T_{m+1}(\mathbf{u})$ for every copula
`A : MultivariateCopula (m + 1)` with uniform `m`-marginals. -/
theorem le_upperSubmarginalBound_of_hasUniformSubmarginals {m : ℕ}
    {A : MultivariateCopula (m + 1)} (hA : HasUniformSubmarginals A)
    (u : Fin (m + 1) → unitInterval) :
    A u ≤ upperSubmarginalBound (m + 1) u := by
  rw [upperSubmarginalBound_succ_def]
  have hle :
      A u - MultivariateCopula.indep (m + 1) u ≤
        (Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Odd J.card)).inf'
          ⟨{(0 : Fin (m + 1))}, by simp⟩ (subsetComplementProd u) := by
    refine (Finset.le_inf'_iff _ _).mpr fun J hJ ↦ ?_
    have hvol := A.hyperrectVol_nonneg (cornerLower_le_cornerUpper u J)
    rw [hyperrectVol_eq_of_hasUniformSubmarginals hA u J,
      (Finset.mem_filter.mp hJ).2.neg_one_pow] at hvol
    linarith
  linarith

private def hatTent (u x : unitInterval) : ℝ :=
  if (u : ℝ) = 0 ∨ (u : ℝ) = 1 then 0
  else if (x : ℝ) ≤ u then (x : ℝ) / u else (1 - (x : ℝ)) / (1 - u)

private lemma hatTent_zero (u : unitInterval) : hatTent u 0 = 0 := by
  simp only [hatTent, Set.Icc.coe_zero, unitInterval.nonneg, ↓reduceIte, zero_div, ite_self]

private lemma hatTent_one (u : unitInterval) : hatTent u 1 = 0 := by
  simp only [hatTent, Set.Icc.coe_one, sub_self, zero_div]
  split_ifs with hu h1
  · rfl
  · exfalso; linarith [lt_of_le_of_ne (unitInterval.le_one u) (by tauto : (u : ℝ) ≠ 1)]
  · rfl

private lemma hatTent_self (u : unitInterval) :
    hatTent u u = if (u : ℝ) = 0 ∨ (u : ℝ) = 1 then 0 else 1 := by
  simp only [hatTent, le_refl, ↓reduceIte]; split_ifs with hu; · rfl
  · exact div_self (by tauto)

private lemma hatTent_sub_bounds (u a b : unitInterval) (hab : (a : ℝ) < b)
    (hu0 : (u : ℝ) ≠ 0) (hu1 : (u : ℝ) ≠ 1) :
    -(1 / (1 - (u : ℝ))) * ((b : ℝ) - a) ≤ hatTent u b - hatTent u a ∧
      hatTent u b - hatTent u a ≤ (1 / (u : ℝ)) * ((b : ℝ) - a) := by
  have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne (unitInterval.nonneg u) hu0.symm
  have h1u_pos : 0 < 1 - (u : ℝ) := sub_pos.mpr (lt_of_le_of_ne (unitInterval.le_one u) hu1)
  have hor : ¬ ((u : ℝ) = 0 ∨ (u : ℝ) = 1) := by tauto
  simp only [hatTent, hor, ↓reduceIte]
  split_ifs with hb ha ha'
  · rw [show (b : ℝ) / u - (a : ℝ) / u = (1 / (u : ℝ)) * ((b : ℝ) - a) by ring]
    have hneg : -(1 / (1 - (u : ℝ))) * ((b : ℝ) - a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hab.le)
    exact ⟨by linarith [show 0 ≤ (1 / (u : ℝ)) * ((b : ℝ) - a) by positivity], le_rfl⟩
  · exfalso; linarith
  · have ha_le : (a : ℝ) / u ≤ 1 := (div_le_one hu_pos).mpr ha'
    have hb_ge : 0 ≤ (1 - (b : ℝ)) / (1 - u) :=
      div_nonneg (unitInterval.one_sub_nonneg b) h1u_pos.le
    have hb_le1 : (1 - (b : ℝ)) / (1 - u) ≤ 1 :=
      (div_le_one h1u_pos).mpr (by linarith [unitInterval.nonneg b])
    have h1 : -(1 / (1 - (u : ℝ))) * ((b : ℝ) - a) ≤ (1 - (b : ℝ)) / (1 - u) - 1 := by
      rw [div_sub_one h1u_pos.ne']
      calc -(1 / (1 - (u : ℝ))) * ((b : ℝ) - a)
          = (-(1 : ℝ) * ((b : ℝ) - a)) / (1 - (u : ℝ)) := by ring
        _ ≤ (1 - (b : ℝ) - (1 - (u : ℝ))) / (1 - (u : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) h1u_pos.le
    have h2 : 1 - (a : ℝ) / u ≤ (1 / (u : ℝ)) * ((b : ℝ) - a) := by
      rw [one_sub_div hu_pos.ne']
      calc ((u : ℝ) - a) / (u : ℝ) ≤ (1 * ((b : ℝ) - a)) / (u : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hu_pos.le
        _ = (1 / (u : ℝ)) * ((b : ℝ) - a) := by ring
    exact ⟨by linarith, by linarith⟩
  · rw [show (1 - (b : ℝ)) / (1 - u) - (1 - (a : ℝ)) / (1 - u) =
        -(1 / (1 - (u : ℝ))) * ((b : ℝ) - a) by ring]
    have hneg : -(1 / (1 - (u : ℝ))) * ((b : ℝ) - a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hab.le)
    exact ⟨le_rfl, by linarith [show 0 ≤ (1 / (u : ℝ)) * ((b : ℝ) - a) by positivity]⟩

private lemma hyperrectVol_prod_fun {d : ℕ} (f : Fin d → unitInterval → ℝ)
    (a b : Fin d → unitInterval) :
    hyperrectVol (fun x : Fin d → unitInterval ↦ ∏ j : Fin d, f j (x j)) a b =
      ∏ j : Fin d, (f j (b j) - f j (a j)) := by
  rw [Finset.prod_sub (fun j ↦ f j (b j)) (fun j ↦ f j (a j)) Finset.univ, hyperrectVol_def,
    Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsplit := (Finset.prod_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := fun j : Fin d ↦ f j (boxVertex a b S j))).symm
  rw [mul_assoc]; congr 1; rw [hsplit]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun j hj ↦ by rw [Finset.mem_sdiff] at hj; simp [hj.2])
    (Finset.prod_congr rfl fun j hj ↦ by simp [hj])

private lemma hyperrectVol_add_const_mul {d : ℕ} (f g : (Fin d → unitInterval) → ℝ) (c : ℝ)
    (a b : Fin d → unitInterval) :
    hyperrectVol (fun x ↦ f x + c * g x) a b =
      hyperrectVol f a b + c * hyperrectVol g a b := by
  simp only [hyperrectVol_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun S _ ↦ by ring

private def tentCopula {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → unitInterval) (c : ℝ)
    (hc_lo : lowerSubmarginalBound (m + 1) u - MultivariateCopula.indep (m + 1) u ≤ c)
    (hc_hi : c ≤ upperSubmarginalBound (m + 1) u - MultivariateCopula.indep (m + 1) u) :
    MultivariateCopula (m + 1) where
  toFun x := MultivariateCopula.indep (m + 1) x + c * ∏ j : Fin (m + 1), hatTent (u j) (x j)
  grounded' := fun x ⟨i, hi⟩ ↦ by
    rw [(MultivariateCopula.indep (m + 1)).map_eq_zero_of_apply_eq_zero hi,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hatTent_zero]), mul_zero, add_zero]
  uniform_margin' i t := by
    obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), j ≠ i := by
      rcases eq_or_ne i 0 with rfl | hne
      · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
      · exact ⟨0, hne.symm⟩
    have hj_val : Function.update (1 : Fin (m + 1) → unitInterval) i t j = 1 :=
      Function.update_of_ne hj t (1 : Fin (m + 1) → unitInterval)
    rw [(MultivariateCopula.indep (m + 1)).uniform_margin,
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj_val, hatTent_one]), mul_zero, add_zero]
  hyperrectVol_nonneg' a b hab := by
    rw [hyperrectVol_add_const_mul, MultivariateCopula.hyperrectVol_indep, hyperrectVol_prod_fun]
    by_cases heq : ∃ j : Fin (m + 1), a j = b j
    · obtain ⟨j, hj⟩ := heq
      have h1 : (∏ i : Fin (m + 1), ((b i : ℝ) - a i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      have h2 : (∏ i : Fin (m + 1), (hatTent (u i) (b i) - hatTent (u i) (a i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      rw [h1, h2, mul_zero, add_zero]
    · push Not at heq
      have hlt : ∀ j : Fin (m + 1), (a j : ℝ) < b j := fun j ↦
        lt_of_le_of_ne (hab j) (Subtype.coe_ne_coe.mpr (heq j))
      by_cases hu_bdry : ∃ j : Fin (m + 1), (u j : ℝ) = 0 ∨ (u j : ℝ) = 1
      · obtain ⟨j, hj⟩ := hu_bdry
        have hhat0 : ∀ x : unitInterval, hatTent (u j) x = 0 := fun x ↦ by
          dsimp [hatTent]; exact ite_eq_left_iff.mpr fun h ↦ (h hj).elim
        have hhat_prod :
            (∏ j : Fin (m + 1), (hatTent (u j) (b j) - hatTent (u j) (a j))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hhat0 (b j), hhat0 (a j), sub_self])
        rw [hhat_prod, mul_zero, add_zero]
        exact Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hab j)
      · push Not at hu_bdry
        let α : Fin (m + 1) → ℝ :=
          fun j ↦ (hatTent (u j) (b j) - hatTent (u j) (a j)) / ((b j : ℝ) - a j)
        have hα_prod :
            (∏ j : Fin (m + 1), (hatTent (u j) (b j) - hatTent (u j) (a j))) =
              (∏ j : Fin (m + 1), ((b j : ℝ) - a j)) * (∏ j : Fin (m + 1), α j) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ by
            simp only [α, mul_div_cancel₀ _ (sub_ne_zero.mpr (hlt j).ne')]
        rw [hα_prod, ← mul_assoc, mul_comm c, mul_assoc, ← mul_one_add]
        refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hab j)) ?_
        let J : Finset (Fin (m + 1)) := Finset.univ.filter (fun j ↦ α j < 0)
        have hα_sign :
            (∏ j : Fin (m + 1), α j) = (-1 : ℝ) ^ J.card * ∏ j : Fin (m + 1), |α j| := by
          rw [← Finset.prod_sdiff (s₁ := J) (s₂ := Finset.univ) (Finset.subset_univ J) (f := α),
            ← Finset.prod_sdiff (s₁ := J) (s₂ := Finset.univ) (Finset.subset_univ J)
              (f := fun j ↦ |α j|)]
          have hJ_neg : (∏ j ∈ J, α j) = (-1 : ℝ) ^ J.card * ∏ j ∈ J, |α j| := by
            have h1 : (∏ j ∈ J, α j) = ∏ j ∈ J, (-1 : ℝ) * |α j| :=
              Finset.prod_congr rfl fun j hj ↦ by
                rw [abs_of_neg (Finset.mem_filter.mp hj).2]; ring
            rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
          have hJc_nonneg : (∏ j ∈ Finset.univ \ J, α j) = ∏ j ∈ Finset.univ \ J, |α j| :=
            Finset.prod_congr rfl fun j hj ↦ by
              have hge0 : 0 ≤ α j := not_lt.mp fun hlt0 ↦
                (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt0⟩)
              rw [abs_of_nonneg hge0]
          rw [hJ_neg, hJc_nonneg]; ring
        have hα_abs_bound : (∏ j : Fin (m + 1), |α j|) * subsetComplementProd u J ≤ 1 := by
          rw [subsetComplementProd_def,
            ← Finset.prod_sdiff (s₁ := J) (s₂ := Finset.univ) (Finset.subset_univ J)
              (f := fun j ↦ |α j|)]
          have hmul :
              ((∏ j ∈ Finset.univ \ J, |α j|) * (∏ j ∈ J, |α j|)) *
                ((∏ j ∈ J, (1 - (u j : ℝ))) * ∏ j ∈ Finset.univ \ J, (u j : ℝ)) =
              (∏ j ∈ J, |α j| * (1 - (u j : ℝ))) *
                (∏ j ∈ Finset.univ \ J, |α j| * (u j : ℝ)) := by
            calc ((∏ j ∈ Finset.univ \ J, |α j|) * (∏ j ∈ J, |α j|)) *
                  ((∏ j ∈ J, (1 - (u j : ℝ))) * ∏ j ∈ Finset.univ \ J, (u j : ℝ))
                = ((∏ j ∈ J, |α j|) * (∏ j ∈ J, (1 - (u j : ℝ)))) *
                    ((∏ j ∈ Finset.univ \ J, |α j|) * (∏ j ∈ Finset.univ \ J, (u j : ℝ))) := by
                  ring
              _ = _ := by rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          rw [hmul]
          have hp1 : (∏ j ∈ J, |α j| * (1 - (u j : ℝ))) ≤ 1 := by
            have hle : (∏ j ∈ J, |α j| * (1 - (u j : ℝ))) ≤ ∏ _ ∈ J, (1 : ℝ) :=
              Finset.prod_le_prod₀
                (fun j _ ↦ mul_nonneg (abs_nonneg _) (unitInterval.one_sub_nonneg (u j)))
                fun j hj ↦ ?_
            · simpa using hle
            · have hlt0 : α j < 0 := (Finset.mem_filter.mp hj).2
              have hdiff_pos : 0 < (b j : ℝ) - a j := sub_pos.mpr (hlt j)
              have h1u_pos : 0 < 1 - (u j : ℝ) :=
                sub_pos.mpr (lt_of_le_of_ne (unitInterval.le_one (u j)) (hu_bdry j).2)
              obtain ⟨hlo, _⟩ := hatTent_sub_bounds (u j) (a j) (b j) (hlt j)
                (hu_bdry j).1 (hu_bdry j).2
              have hα_lo : -(1 / (1 - (u j : ℝ))) ≤ α j := (le_div_iff₀ hdiff_pos).mpr hlo
              rw [abs_of_neg hlt0]
              exact (mul_le_mul_of_nonneg_right (by linarith) h1u_pos.le).trans_eq
                (one_div_mul_cancel h1u_pos.ne')
          have hp2 : (∏ j ∈ Finset.univ \ J, |α j| * (u j : ℝ)) ≤ 1 := by
            have hle :
                (∏ j ∈ Finset.univ \ J, |α j| * (u j : ℝ)) ≤ ∏ _ ∈ Finset.univ \ J, (1 : ℝ) :=
              Finset.prod_le_prod₀
                (fun j _ ↦ mul_nonneg (abs_nonneg _) (unitInterval.nonneg (u j)))
                fun j hj ↦ ?_
            · simpa using hle
            · have hge0 : 0 ≤ α j := not_lt.mp fun hlt0 ↦
                (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt0⟩)
              have hdiff_pos : 0 < (b j : ℝ) - a j := sub_pos.mpr (hlt j)
              have hu_pos : 0 < (u j : ℝ) :=
                lt_of_le_of_ne (unitInterval.nonneg (u j)) (hu_bdry j).1.symm
              obtain ⟨_, hhi⟩ := hatTent_sub_bounds (u j) (a j) (b j) (hlt j)
                (hu_bdry j).1 (hu_bdry j).2
              have hα_hi : α j ≤ 1 / (u j : ℝ) := by rw [div_le_iff₀ hdiff_pos]; linarith
              rw [abs_of_nonneg hge0]
              exact (mul_le_mul_of_nonneg_right hα_hi hu_pos.le).trans_eq
                (one_div_mul_cancel hu_pos.ne')
          exact (mul_le_mul hp1 hp2
            (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (unitInterval.nonneg _))
            zero_le_one).trans_eq (mul_one 1)
        have hw_c : 0 ≤ subsetComplementProd u J + (-1 : ℝ) ^ J.card * c := by
          rcases Nat.even_or_odd J.card with hJev | hJod
          · rw [hJev.neg_one_pow, one_mul]; rw [lowerSubmarginalBound_def] at hc_lo
            have hinf_le :=
              Finset.inf'_le (subsetComplementProd u) (by simp [hJev] : J ∈
                Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Even J.card))
            linarith
          · rw [hJod.neg_one_pow]; rw [upperSubmarginalBound_succ_def] at hc_hi
            have hinf_le :=
              Finset.inf'_le (subsetComplementProd u) (by simp [hJod] : J ∈
                Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Odd J.card))
            linarith
        rw [hα_sign]
        have hstep := mul_le_mul_of_nonneg_right (by linarith :
          -((-1 : ℝ) ^ J.card * c) ≤ subsetComplementProd u J)
          (Finset.prod_nonneg (s := Finset.univ) fun (j : Fin (m + 1)) _ ↦ abs_nonneg (α j))
        linarith [mul_comm (subsetComplementProd u J) (∏ j : Fin (m + 1), |α j|)]

private lemma tentCopula_hasUniformSubmarginals {m : ℕ} (hm : 1 ≤ m)
    (u : Fin (m + 1) → unitInterval) (c : ℝ)
    (hc_lo : lowerSubmarginalBound (m + 1) u - MultivariateCopula.indep (m + 1) u ≤ c)
    (hc_hi : c ≤ upperSubmarginalBound (m + 1) u - MultivariateCopula.indep (m + 1) u) :
    HasUniformSubmarginals (tentCopula hm u c hc_lo hc_hi) := by
  rw [hasUniformSubmarginals_iff_apply]
  intro j y
  rw [← MultivariateCopula.toFun_eq_coe]; dsimp [tentCopula]
  rw [(hasUniformSubmarginals_iff_apply (MultivariateCopula.indep (m + 1))).mp
      (hasUniformSubmarginals_indep m) j y,
    Finset.prod_eq_zero (i := j) (Finset.mem_univ j) (by simp [hatTent_one]), mul_zero, add_zero]

private lemma tentCopula_apply_self {m : ℕ} (hm : 1 ≤ m)
    (u : Fin (m + 1) → unitInterval) (c : ℝ)
    (hc_lo : lowerSubmarginalBound (m + 1) u - MultivariateCopula.indep (m + 1) u ≤ c)
    (hc_hi : c ≤ upperSubmarginalBound (m + 1) u - MultivariateCopula.indep (m + 1) u) :
    tentCopula hm u c hc_lo hc_hi u = MultivariateCopula.indep (m + 1) u + c := by
  rw [← MultivariateCopula.toFun_eq_coe]; dsimp [tentCopula]
  by_cases hu_bdry : ∃ j : Fin (m + 1), (u j : ℝ) = 0 ∨ (u j : ℝ) = 1
  · obtain ⟨j, hj⟩ := hu_bdry
    have hprod0 : (∏ k : Fin (m + 1), hatTent (u k) (u k)) = 0 :=
      Finset.prod_eq_zero (i := j) (Finset.mem_univ j)
        (by rw [hatTent_self]; exact ite_eq_left_iff.mpr fun h ↦ (h hj).elim)
    have hc0 : c = 0 := by
      rcases hj with hj0 | hj1
      · have hj' : u j = 0 := Subtype.ext hj0
        have hS := lowerSubmarginalBound_eq_zero_of_apply_eq_zero hj'
        have hT := upperSubmarginalBound_eq_zero_of_apply_eq_zero hm hj'
        have hI := (MultivariateCopula.indep (m + 1)).map_eq_zero_of_apply_eq_zero hj'
        linarith
      · obtain ⟨j', hj'⟩ : ∃ j' : Fin (m + 1), j' ≠ j := by
          rcases eq_or_ne j 0 with rfl | hne
          · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
          · exact ⟨0, hne.symm⟩
        have h1_even : subsetComplementProd u {j, j'} = 0 := by
          rw [subsetComplementProd_def]
          exact mul_eq_zero_of_left
            (Finset.prod_eq_zero (i := j) (Finset.mem_insert_self j {j'}) (by simp [hj1])) _
        have hS_ge : MultivariateCopula.indep (m + 1) u ≤ lowerSubmarginalBound (m + 1) u := by
          rw [lowerSubmarginalBound_def]
          have hinf_le :
              (Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Even J.card)).inf'
                ⟨∅, by simp⟩ (subsetComplementProd u) ≤ 0 :=
            (Finset.inf'_le (subsetComplementProd u)
              (by simp [Finset.card_pair hj'.symm] : ({j, j'} : Finset (Fin (m + 1))) ∈
                Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Even J.card))).trans_eq
              h1_even
          linarith
        have h1_odd : subsetComplementProd u {j} = 0 := by
          rw [subsetComplementProd_def]
          exact mul_eq_zero_of_left
            (Finset.prod_eq_zero (i := j) (Finset.mem_singleton_self j) (by simp [hj1])) _
        have hT_le : upperSubmarginalBound (m + 1) u ≤ MultivariateCopula.indep (m + 1) u := by
          rw [upperSubmarginalBound_succ_def]
          have hinf_le :
              (Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Odd J.card)).inf'
                ⟨{(0 : Fin (m + 1))}, by simp⟩ (subsetComplementProd u) ≤ 0 :=
            (Finset.inf'_le (subsetComplementProd u) (by simp : ({j} : Finset (Fin (m + 1))) ∈
              Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Odd J.card))).trans_eq
              h1_odd
          linarith
        linarith
    rw [hprod0, hc0, mul_zero, add_zero]
  · push Not at hu_bdry
    have hprod1 : (∏ j : Fin (m + 1), hatTent (u j) (u j)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        have hor : ¬ ((u j : ℝ) = 0 ∨ (u j : ℝ) = 1) := not_or.mpr ⟨(hu_bdry j).1, (hu_bdry j).2⟩
        rw [hatTent_self, ite_eq_right_iff.mpr fun h ↦ (hor h).elim]
    rw [hprod1, mul_one]

/-- Sharpness of the lower bound $S_{m+1}(\mathbf{u})$: for every $d = m + 1 \ge 2$ (`1 ≤ m`) and
$\mathbf{u} \in [0, 1]^d$, there exists $A \in \mathcal{C}_d^{\Pi_{d-1}}$ with
$A(\mathbf{u}) = S_d(\mathbf{u})$. -/
theorem exists_copula_eq_lowerSubmarginalBound {m : ℕ} (hm : 1 ≤ m)
    (u : Fin (m + 1) → unitInterval) :
    ∃ A : MultivariateCopula (m + 1),
      HasUniformSubmarginals A ∧ A u = lowerSubmarginalBound (m + 1) u := by
  let c : ℝ := lowerSubmarginalBound (m + 1) u - MultivariateCopula.indep (m + 1) u
  have hc_hi : c ≤ upperSubmarginalBound (m + 1) u - MultivariateCopula.indep (m + 1) u := by
    linarith [lowerSubmarginalBound_le_indep (m + 1) u, indep_le_upperSubmarginalBound (m + 1) u,
      show c = lowerSubmarginalBound (m + 1) u - MultivariateCopula.indep (m + 1) u from rfl]
  refine ⟨tentCopula hm u c le_rfl hc_hi,
    tentCopula_hasUniformSubmarginals hm u c le_rfl hc_hi, ?_⟩
  rw [tentCopula_apply_self]; ring

/-- Sharpness of the upper bound $T_{m+1}(\mathbf{u})$: for every $d = m + 1 \ge 2$ (`1 ≤ m`) and
$\mathbf{u} \in [0, 1]^d$, there exists $A \in \mathcal{C}_d^{\Pi_{d-1}}$ with
$A(\mathbf{u}) = T_d(\mathbf{u})$. -/
theorem exists_copula_eq_upperSubmarginalBound {m : ℕ} (hm : 1 ≤ m)
    (u : Fin (m + 1) → unitInterval) :
    ∃ A : MultivariateCopula (m + 1),
      HasUniformSubmarginals A ∧ A u = upperSubmarginalBound (m + 1) u := by
  let c : ℝ := upperSubmarginalBound (m + 1) u - MultivariateCopula.indep (m + 1) u
  have hc_lo : lowerSubmarginalBound (m + 1) u - MultivariateCopula.indep (m + 1) u ≤ c := by
    linarith [lowerSubmarginalBound_le_indep (m + 1) u, indep_le_upperSubmarginalBound (m + 1) u,
      show c = upperSubmarginalBound (m + 1) u - MultivariateCopula.indep (m + 1) u from rfl]
  refine ⟨tentCopula hm u c hc_lo le_rfl,
    tentCopula_hasUniformSubmarginals hm u c hc_lo le_rfl, ?_⟩
  rw [tentCopula_apply_self]; ring

end Papers.arxiv_2608_18286
