module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28376.ConstructionShrink

/-!
# Construction on $[0, 1]$ and Proof of Abelian-Square Avoidance

This module formalizes Subsections 4.6 and 4.7 of Salo–Vukusic–Wilson (`arXiv:2610.28376v1`)
under standard Lean axioms:

- The initial base colouring `unitBaseColouring` ($f_0$) and initial admissible covering
  `unitBaseCovering` ($\mathcal{S}_0$) on $[0, 1]$ (`def:constr-0-1`), with
  $\ell_{\min}(f_0) = \delta_0 = 1$.
- Well-definedness, $\ell_{\min}$ tracking, and Cauchy convergence of $f_0, f_1, \dots$ to a
  measurable limit colouring $f$ (`lem:well-def`), vanishing of maximum interior interval length
  (`lem:sas-get-small`), and proof that $f$ avoids abelian squares on $[0, 1]$
  (`thm:constr-0-1-works`).

## Main declarations

- `Papers.«arxiv-2610.28376».unitBaseColouring`, `Papers.«arxiv-2610.28376».unitBaseCovering`,
  `Papers.«arxiv-2610.28376».lmin_unitBaseColouring`: initial base setup (`def:constr-0-1`).
- `Papers.«arxiv-2610.28376».unitInitState`, `Papers.«arxiv-2610.28376».unitConstrState`,
  `Papers.«arxiv-2610.28376».unitConstrFun`, `Papers.«arxiv-2610.28376».unitConstrCovering`,
  `Papers.«arxiv-2610.28376».lem_well_def`, `Papers.«arxiv-2610.28376».lem_sas_get_small`,
  `Papers.«arxiv-2610.28376».unitLimitColouring`,
  `Papers.«arxiv-2610.28376».thm_constr_0_1_works`: the $[0, 1]$ construction and avoidance proof.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsections 4.6–4.7
  (`sec:construction`, `def:constr-0-1`, `lem:well-def`, `sec:construction-01-proof`,
  `lem:sas-get-small`, `thm:constr-0-1-works`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### Initial colouring and covering on $[0, 1]$ (`def:constr-0-1`) -/

/-- Initial colouring $f_0 : \mathbb{R} \to \{R, G, B\}$ monochromatic on $[0, 1)$
(`def:constr-0-1`). -/
noncomputable def unitBaseColouring (t : ℝ) : Colour :=
  if t < -1 then .B
  else if t < 0 then .R
  else if t < 1 then .G
  else if t < 2 then .B
  else .R

theorem unitBaseColouring_def :
    unitBaseColouring = fun t ↦
      if t < -1 then .B
      else if t < 0 then .R
      else if t < 1 then .G
      else if t < 2 then .B
      else .R := by
  rfl

@[simp]
theorem unitBaseColouring_apply (t : ℝ) :
    unitBaseColouring t =
      if t < -1 then .B
      else if t < 0 then .R
      else if t < 1 then .G
      else if t < 2 then .B
      else .R := by
  rfl

/-- Measurability of the initial piecewise-constant colouring `unitBaseColouring`. -/
theorem measurable_unitBaseColouring : Measurable unitBaseColouring := by
  rw [unitBaseColouring_def]
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- Initial admissible square covering $\mathcal{S}_0 = ([-1, 0], [0, 1], [1, 2])$ for
`unitBaseColouring` (`def:constr-0-1`). -/
def unitBaseCovering : List SquareArea :=
  [⟨-1, 0, .typeA, .B, .R, .G⟩, ⟨0, 1, .typeA, .R, .G, .B⟩, ⟨1, 2, .typeA, .G, .B, .R⟩]

theorem unitBaseCovering_def :
    unitBaseCovering =
      [⟨-1, 0, .typeA, .B, .R, .G⟩, ⟨0, 1, .typeA, .R, .G, .B⟩,
        ⟨1, 2, .typeA, .G, .B, .R⟩] := by
  rfl

private lemma unitBaseCovering_validWit_one :
    ∀ K ∈ unitBaseCovering, K.ValidWit unitBaseColouring 1 := by
  intro K hK
  simp only [unitBaseCovering, List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl
  · rw [SquareArea.validWit_typeA_iff, isTypeAWit_def, isColourPerm_iff]
    refine ⟨⟨by decide, by decide, by decide⟩, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
      intro t ht <;> simp only [unitBaseColouring_apply] <;>
      split_ifs <;> first | rfl | linarith [ht.1, ht.2]
  · rw [SquareArea.validWit_typeA_iff, isTypeAWit_def, isColourPerm_iff]
    refine ⟨⟨by decide, by decide, by decide⟩, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
      intro t ht <;> simp only [unitBaseColouring_apply] <;>
      split_ifs <;> first | rfl | linarith [ht.1, ht.2]
  · rw [SquareArea.validWit_typeA_iff, isTypeAWit_def, isColourPerm_iff]
    refine ⟨⟨by decide, by decide, by decide⟩, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
      intro t ht <;> simp only [unitBaseColouring_apply] <;>
      split_ifs <;> first | rfl | linarith [ht.1, ht.2]

/-- Every square area in `unitBaseCovering` has witness margin `deltaSeq 0 / 4`. -/
theorem unitBaseCovering_validWit :
    ∀ K ∈ unitBaseCovering, K.ValidWit unitBaseColouring (deltaSeq 0 / 4) := by
  intro K hK
  rw [deltaSeq_zero]
  exact (unitBaseCovering_validWit_one K hK).mono (by norm_num) (by norm_num)

/-- `unitBaseCovering` is an admissible square covering for `unitBaseColouring`. -/
theorem isAdmissibleCovering_unitBaseCovering :
    IsAdmissibleCovering unitBaseColouring unitBaseCovering := by
  rw [isAdmissibleCovering_def]
  refine ⟨by decide,
    fun I hI ↦ (SquareArea.valid_def _ _).mpr ⟨1, unitBaseCovering_validWit_one I hI⟩,
    rfl, rfl, fun i hi ↦ ?_, fun i hi hbl ↦ ?_, fun i hi hbr ↦ ?_⟩
  · have hi2 : i = 0 ∨ i = 1 := by simp [unitBaseCovering] at hi; omega
    rcases hi2 with rfl | rfl <;>
      exact (admissiblePair_def _ _).mpr (Or.inl (by simp [unitBaseCovering, overlapFree_def]))
  · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp [unitBaseCovering] at hi; omega
    rcases hi3 with rfl | rfl | rfl <;> simp [unitBaseCovering] at hbl
  · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp [unitBaseCovering] at hi; omega
    rcases hi3 with rfl | rfl | rfl <;> simp [unitBaseCovering] at hbr

/-- Exact shortest monochromatic interval length $\ell_{\min}(f_0) = \delta_0 = 1$. -/
theorem lmin_unitBaseColouring :
    lmin unitBaseColouring = ENNReal.ofReal (deltaSeq 0) := by
  rw [deltaSeq_zero]
  apply le_antisymm
  · have hv : IsTypeAWit unitBaseColouring 0 1 1 .R .G .B :=
      (SquareArea.validWit_typeA_iff).mp
        (unitBaseCovering_validWit_one ⟨0, 1, .typeA, .R, .G, .B⟩ (by simp [unitBaseCovering]))
    simpa using hv.lmin_le_length
  · refine le_lmin_of_cover fun x ↦ ?_
    by_cases hx1 : x < -1
    · refine ⟨Iio (-1), ordConnected_Iio, hx1, fun t ht ↦ ?_, ?_⟩
      · simp [unitBaseColouring_apply, mem_Iio.mp ht, hx1]
      · simp [Real.volume_Iio]
    · push Not at hx1
      by_cases hx2 : x < 0
      · refine ⟨Ico (-1) 0, ordConnected_Ico, ⟨hx1, hx2⟩, fun t ht ↦ ?_, ?_⟩
        · simp [unitBaseColouring_apply, not_lt.mpr ht.1, ht.2, not_lt.mpr hx1, hx2]
        · rw [Real.volume_Ico]; norm_num
      · push Not at hx2
        by_cases hx3 : x < 1
        · refine ⟨Ico 0 1, ordConnected_Ico, ⟨hx2, hx3⟩, fun t ht ↦ ?_, ?_⟩
          · simp [unitBaseColouring_apply, show ¬ t < -1 by linarith [ht.1],
              not_lt.mpr ht.1, ht.2, show ¬ x < -1 by linarith, not_lt.mpr hx2, hx3]
          · rw [Real.volume_Ico]; norm_num
        · push Not at hx3
          by_cases hx4 : x < 2
          · refine ⟨Ico 1 2, ordConnected_Ico, ⟨hx3, hx4⟩, fun t ht ↦ ?_, ?_⟩
            · simp [unitBaseColouring_apply, show ¬ t < -1 by linarith [ht.1],
                show ¬ t < 0 by linarith [ht.1], not_lt.mpr ht.1, ht.2,
                show ¬ x < -1 by linarith, show ¬ x < 0 by linarith, not_lt.mpr hx3, hx4]
            · rw [Real.volume_Ico]; norm_num
          · push Not at hx4
            refine ⟨Ici 2, ordConnected_Ici, hx4, fun t ht ↦ ?_, ?_⟩
            · simp only [mem_Ici] at ht
              simp [unitBaseColouring_apply, show ¬ t < -1 by linarith,
                show ¬ t < 0 by linarith, show ¬ t < 1 by linarith, not_lt.mpr ht,
                show ¬ x < -1 by linarith, show ¬ x < 0 by linarith,
                show ¬ x < 1 by linarith, not_lt.mpr hx4]
            · simp [Real.volume_Ici]

/-! ### Construction on $[0, 1]$, `lem:well-def`, and `thm:constr-0-1-works` -/

/-- Initial construction state at $k = 0$ on $[0, 1]$ (`def:constr-0-1`). -/
noncomputable def unitInitState : ConstrState 0 where
  g := unitBaseColouring
  S := unitBaseCovering
  plan := .chooseLongest
  hg := measurable_unitBaseColouring
  hlen := by simp [unitBaseCovering]
  hS := isAdmissibleCovering_unitBaseCovering
  hwit := unitBaseCovering_validWit
  hlmin := Or.inl lmin_unitBaseColouring
  hplan := constrPlanInv_chooseLongest _

/-- State at step `k` of the $[0, 1]$ construction (`def:constr-0-1`). -/
noncomputable def unitConstrState (k : ℕ) : ConstrState k :=
  (Nat.zero_add k) ▸ stepConstrSeq 0 unitInitState k

@[simp]
theorem unitConstrState_zero : unitConstrState 0 = unitInitState := by
  rw [unitConstrState, stepConstrSeq_zero]

@[simp]
theorem unitConstrState_succ (k : ℕ) :
    unitConstrState (k + 1) = stepConstrState k (unitConstrState k) := by
  rw [unitConstrState, unitConstrState, stepConstrSeq_succ,
    stepConstrState_cast (Nat.zero_add k) (stepConstrSeq 0 unitInitState k)]

/-- Colouring $f_k : \mathbb{R} \to \{R, G, B\}$ at step $k$ of the $[0, 1]$ construction
(`def:constr-0-1`). -/
noncomputable def unitConstrFun (k : ℕ) : ℝ → Colour :=
  (unitConstrState k).g

theorem unitConstrFun_def (k : ℕ) : unitConstrFun k = (unitConstrState k).g := by
  rfl

@[simp]
theorem unitConstrFun_apply (k : ℕ) (t : ℝ) : unitConstrFun k t = (unitConstrState k).g t := by
  rfl

/-- Admissible square covering $\mathcal{S}_k$ at step $k$ of the $[0, 1]$ construction
(`def:constr-0-1`). -/
noncomputable def unitConstrCovering (k : ℕ) : List SquareArea :=
  (unitConstrState k).S

theorem unitConstrCovering_def (k : ℕ) : unitConstrCovering k = (unitConstrState k).S := by
  rfl

@[simp]
theorem unitConstrCovering_length (k : ℕ) :
    (unitConstrCovering k).length = (unitConstrState k).S.length := by
  rfl

private lemma unitConstrCovering_hlen (k : ℕ) : 3 ≤ (unitConstrCovering k).length :=
  (unitConstrState k).hlen

theorem measurable_unitConstrFun (k : ℕ) : Measurable (unitConstrFun k) :=
  (unitConstrState k).hg

private theorem unitConstrFun_distReal_step (k : ℕ) :
    distReal (unitConstrFun (k + 1)) (unitConstrFun k) ≤ ENNReal.ofReal (deltaSeq (k + 1)) := by
  rw [unitConstrFun_def, unitConstrState_succ]
  exact stepConstrState_distReal k (unitConstrState k)

private theorem unitConstrCovering_endpoints (k : ℕ) :
    (unitConstrCovering k)[0]'(by have := unitConstrCovering_hlen k; omega) =
        ⟨-1, 0, .typeA, .B, .R, .G⟩ ∧
      (unitConstrCovering k)[(unitConstrCovering k).length - 1]'(by
          have := unitConstrCovering_hlen k; omega) =
        ⟨1, 2, .typeA, .G, .B, .R⟩ := by
  induction k with
  | zero => simp [unitConstrCovering, unitInitState, unitBaseCovering]
  | succ k ih =>
    obtain ⟨h0, hlast⟩ := stepConstrState_endpoints k (unitConstrState k)
    refine ⟨?_, ?_⟩
    · simpa only [unitConstrCovering, unitConstrState_succ] using h0.trans ih.1
    · simpa only [unitConstrCovering, unitConstrState_succ] using hlast.trans ih.2

/-- **Lemma (`lem:well-def`)**: Every colouring $f_k$ in `def:constr-0-1` satisfies
$\ell_{\min}(f_k) \in \{\delta_k, \delta_k / 4\}$, and $(f_k)_{k \ge 0}$ is Cauchy and converges
in $\mathcal{M}$ to a limit colouring `fLim` with
$d_{\mathbb{R}}(f_{\mathrm{lim}}, f_k) \le \Delta_{k+1}$. -/
theorem lem_well_def :
    (∀ k, lmin (unitConstrFun k) = ENNReal.ofReal (deltaSeq k) ∨
      lmin (unitConstrFun k) = ENNReal.ofReal (deltaSeq k / 4)) ∧
    CauchySeq (fun k ↦
      ColouringSpace.mk (unitConstrFun k) (measurable_unitConstrFun k).nullMeasurable) ∧
    ∃ fLim : ColouringSpace,
      Tendsto (fun k ↦
        ColouringSpace.mk (unitConstrFun k) (measurable_unitConstrFun k).nullMeasurable)
        atTop (𝓝 fLim) ∧
      ∀ k, distReal (fLim : ℝ → Colour) (unitConstrFun k) ≤ ENNReal.ofReal (deltaTail (k + 1)) :=
  ⟨fun k ↦ (unitConstrState k).hlmin,
    cauchySeq_of_distReal_step_le (fun k ↦ (measurable_unitConstrFun k).nullMeasurable)
      unitConstrFun_distReal_step,
    exists_limit_of_distReal_step_le (fun k ↦ (measurable_unitConstrFun k).nullMeasurable)
      unitConstrFun_distReal_step⟩

private lemma unitCast_S {k₁ k₂ : ℕ} (hk : k₁ = k₂) (st : ConstrState k₁) :
    (hk ▸ st).S = st.S := by
  subst hk; rfl

private lemma unitConstrCovering_eq_seq (k : ℕ) :
    unitConstrCovering k = (stepConstrSeq 0 unitInitState k).S := by
  rw [unitConstrCovering_def, unitConstrState, unitCast_S]

/-- **Lemma (`lem:sas-get-small`)**: The maximum length of the interior square areas of
$\mathcal{S}_k$ tends to $0$ as $k \to \infty$. -/
theorem lem_sas_get_small :
    Tendsto (fun k ↦ interiorMaxLen (unitConstrCovering k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, -, hN⟩ := stepConstrState_shrink_exists 0 unitInitState (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  have hmono : interiorMaxLen (unitConstrCovering (N + d)) ≤
      interiorMaxLen (unitConstrCovering N) := by
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have hstep : interiorMaxLen (unitConstrCovering (N + d + 1)) ≤
          interiorMaxLen (unitConstrCovering (N + d)) := by
        rw [unitConstrCovering_def, unitConstrState_succ]
        exact stepConstrState_interiorMaxLen_mono (N + d) (unitConstrState (N + d))
      exact hstep.trans ih
  have hN' : interiorMaxLen (unitConstrCovering N) ≤ ε / 2 := by
    rwa [unitConstrCovering_eq_seq]
  have hnn := interiorMaxLen_nonneg (unitConstrCovering (N + d))
  rw [Real.dist_0_eq_abs, abs_of_nonneg hnn]
  linarith

theorem exists_unitLimitColouring :
    ∃ gLim : ℝ → Colour, ∃ hgLim : Measurable gLim,
      Tendsto (fun k ↦
        ColouringSpace.mk (unitConstrFun k) (measurable_unitConstrFun k).nullMeasurable)
        atTop (𝓝 (ColouringSpace.mk gLim hgLim.nullMeasurable)) ∧
        ∀ k, distReal gLim (unitConstrFun k) ≤ ENNReal.ofReal (deltaTail (k + 1)) :=
  exists_measurable_limit_of_distReal_step_le (fun k ↦ (measurable_unitConstrFun k).nullMeasurable)
    unitConstrFun_distReal_step

/-- Measurable limit colouring $f = \lim_{k \to \infty} f_k$ of the $[0, 1]$ construction. -/
noncomputable def unitLimitColouring : ℝ → Colour :=
  exists_unitLimitColouring.choose

/-- Measurability of `unitLimitColouring`. -/
theorem measurable_unitLimitColouring : Measurable unitLimitColouring :=
  exists_unitLimitColouring.choose_spec.choose

/-- Convergence $f_k \to f$ in `ColouringSpace` ($\mathcal{M}$). -/
theorem tendsto_unitConstrFun :
    Tendsto (fun k ↦
      ColouringSpace.mk (unitConstrFun k) (measurable_unitConstrFun k).nullMeasurable)
      atTop (𝓝 (ColouringSpace.mk unitLimitColouring
        measurable_unitLimitColouring.nullMeasurable)) :=
  exists_unitLimitColouring.choose_spec.choose_spec.1

/-- Tail $d_{\mathbb{R}}$ distance bound $d_{\mathbb{R}}(f, f_k) \le \Delta_{k+1}$. -/
theorem distReal_unitLimitColouring_le (k : ℕ) :
    distReal unitLimitColouring (unitConstrFun k) ≤ ENNReal.ofReal (deltaTail (k + 1)) :=
  exists_unitLimitColouring.choose_spec.choose_spec.2 k

/-- **Theorem (`thm:constr-0-1-works`)**: The limit colouring `unitLimitColouring` avoids abelian
squares on $[0, 1]$. -/
theorem thm_constr_0_1_works : AvoidsAbelianSquaresOn (Icc 0 1) unitLimitColouring := by
  rw [avoidsAbelianSquaresOn_def]
  intro U hU_Icc hU_sq
  have hloc : ∀ k : ℕ, ∃ (m : ℕ), 1 ≤ m ∧ ∃ hm_lt : m + 1 < (unitConstrCovering k).length,
      U ⊆ expandIcc ((unitConstrCovering k)[m]'(by omega)).set (deltaTail (k + 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, le_rfl, by simp [unitConstrCovering, unitInitState, unitBaseCovering], ?_⟩
      have hset : ((unitConstrCovering 0)[1]'(by
          simp [unitConstrCovering, unitInitState, unitBaseCovering])).set = Icc 0 1 := by
        simp [unitConstrCovering, unitInitState, unitBaseCovering]
      rw [hset, expandIcc_Icc (by norm_num)]
      have hδ := deltaTail_nonneg 1
      exact hU_Icc.trans (Icc_subset_Icc (by linarith) (by linarith))
    | succ k ih =>
      obtain ⟨h0, hlast⟩ := unitConstrCovering_endpoints k
      have hU_bd : U ⊆ Icc ((unitConstrState k).S[0]'(by have := (unitConstrState k).hlen; omega)).y
          ((unitConstrState k).S[(unitConstrState k).S.length - 1]'(by
            have := (unitConstrState k).hlen; omega)).x := by
        have h0' : (unitConstrState k).S[0]'(by have := (unitConstrState k).hlen; omega) =
            ⟨-1, 0, .typeA, .B, .R, .G⟩ := h0
        have hlast' : (unitConstrState k).S[(unitConstrState k).S.length - 1]'(by
            have := (unitConstrState k).hlen; omega) = ⟨1, 2, .typeA, .G, .B, .R⟩ := hlast
        rw [h0', hlast']
        exact hU_Icc
      have hdist : distReal unitLimitColouring (stepConstrState k (unitConstrState k)).g ≤
          ENNReal.ofReal (deltaTail (k + 2)) := by
        rw [← unitConstrState_succ k]
        exact distReal_unitLimitColouring_le (k + 1)
      have hstep := stepConstrState_step_abelianSquare k (unitConstrState k)
        measurable_unitLimitColouring.nullMeasurable hU_sq hdist hU_bd ih
      simpa only [unitConstrCovering_def, unitConstrState_succ] using hstep
  have hlen_bound : ∀ k : ℕ,
      intervalLength U ≤ interiorMaxLen (unitConstrCovering k) + 2 * deltaTail (k + 1) := by
    intro k
    obtain ⟨m, hm1, hm_lt, hUm⟩ := hloc k
    let M := (unitConstrCovering k)[m]'(by omega)
    have hM_lt : M.x < M.y :=
      ((unitConstrState k).hS.valid_getElem m (by rw [← unitConstrCovering_length]; omega)).lt
    have hfin : volume (Icc (M.x - deltaTail (k + 1)) (M.y + deltaTail (k + 1))) ≠ ⊤ :=
      measure_Icc_lt_top.ne
    have hle_vol : intervalLength U ≤
        ((unitConstrCovering k)[m]'(by omega)).length + 2 * deltaTail (k + 1) := by
      rw [SquareArea.set_eq, expandIcc_Icc hM_lt.le] at hUm
      have hmr := measureReal_mono hUm hfin
      rw [Real.volume_real_Icc_of_le (by linarith [deltaTail_nonneg (k + 1)])] at hmr
      rw [intervalLength_def, SquareArea.length_eq]
      linarith
    exact hle_vol.trans (add_le_add (le_interiorMaxLen hm1 hm_lt) le_rfl)
  have htend_zero : Tendsto (fun k ↦ interiorMaxLen (unitConstrCovering k) + 2 * deltaTail (k + 1))
      atTop (𝓝 0) := by
    have h1 := lem_sas_get_small
    have h2 : Tendsto (fun k ↦ 2 * deltaTail (k + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_deltaTail_zero.comp (tendsto_add_atTop_nat 1)).const_mul 2
    simpa using h1.add h2
  have hle_zero : intervalLength U ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend_zero hlen_bound
  exact not_lt_of_ge hle_zero hU_sq.intervalLength_pos

end Papers.arxiv_2610_28376
