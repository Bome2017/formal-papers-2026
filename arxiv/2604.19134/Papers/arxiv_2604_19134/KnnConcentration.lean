module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Kiyoto Yoshino, "Arc search in
   graphs via Szegedy walks", arXiv:2604.19134 (v1), https://arxiv.org/abs/2604.19134v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19134.CompleteBipartiteSearch

/-!
# Asymptotic Concentration of $\boldsymbol{\beta}_+$ on $K_{n,n}$

Formalizes Section 6 ("Remarks and discussions") of Sho Kubota and Kiyoto Yoshino, *Arc search in
graphs via Szegedy walks* (`arXiv:2604.19134v1`, `main_02.tex`):
vanishing of the second and third error terms as $n \to \infty$, Lemma 6.1, and
Proposition 6.2 showing that the squared amplitude $|(\boldsymbol{\beta}_+)_z|^2$ concentrates
equally on the marked arc $a$ and its inverse $a^{-1}$ ($\frac{1}{2}$ each) and vanishes on all
other arcs.

## Main declarations

- **Vanishing error terms (Section 6, line 1264)**:
  `tendsto_arcL2Norm_szegedyWalk_betaNeg_add_betaPos`,
  `tendsto_arcL2Norm_arcInitialState_sub_I_smul_knnBetaNeg`.
- **Lemma 6.1**: `knnBetaPos_apply_symm`.
- **Proposition 6.2 (asymptotic concentration of $\boldsymbol{\beta}_+$)**:
  `norm_knnBetaPos_apply_self_lt`, `tendsto_norm_knnBetaPos_self`,
  `norm_sq_knnBetaPos_apply_self`, `norm_sq_knnBetaPos_apply_symm`,
  `tendsto_norm_sq_knnBetaPos_self`, `tendsto_norm_sq_knnBetaPos_symm`,
  `tendsto_norm_sq_knnBetaPos_mem_pair`, `sum_norm_sq_knnBetaPos_compl_pair`,
  `tendsto_sum_norm_sq_knnBetaPos_compl_pair`, `norm_sq_knnBetaPos_le_of_ne`,
  `tendsto_norm_sq_knnBetaPos_of_ne`, `tendsto_sub_norm_sq_knnBetaPos_ite`,
  `exists_dart_seq_knnBetaPos_of_ne_tendsto_zero`.

## Source correspondence

- Section 6 (`main_02.tex:1259–1339`): error-term limits (`main_02.tex:1264`), Lemma 6.1
  (`main_02.tex:1269–1297`), and Proposition 6.2 (`main_02.tex:1299–1338`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19134

open Filter Finset Matrix SimpleGraph Topology

/-! ### 1. Vanishing of the Second and Third Error Terms as $n \to \infty$ -/

section ErrorTermLimits

/-- For any sequence of marked arcs $a_n$ on $K_{n,n}$,
$\lim_{n \to \infty}
\|U_{\sigma_{a_n}}^{t^*(n)}(i\boldsymbol{\beta}_-) + \boldsymbol{\beta}_+\| = 0$. -/
theorem tendsto_arcL2Norm_szegedyWalk_betaNeg_add_betaPos
    (a : ∀ n : ℕ, 1 ≤ n → (knnGraph n).Dart) :
    Filter.Tendsto
      (fun n : ℕ ↦
        if h : 1 ≤ n then
          arcL2Norm (knnGraph n)
            ((szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) (a n h)) ^
              knnMeasurementTime n) *ᵥ (Complex.I • knnBetaNeg (a n h)) + knnBetaPos (a n h))
        else 0)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_sqrt_knn_one_sub_lambda
    (Filter.Eventually.of_forall fun n ↦ by
      split_ifs with h <;> [exact arcL2Norm_nonneg (knnGraph n) _; exact le_rfl])
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ by
      have hn1 : 1 ≤ n := by omega
      simp only [hn1, ↓reduceDIte]
      exact arcL2Norm_szegedyWalk_knnMeasurementTime_betaNeg_add_betaPos_le hn (a n hn1)⟩)

/-- For any sequence of marked arcs $a_n$ on $K_{n,n}$,
$\lim_{n \to \infty} \|\mathbf{j} - i\boldsymbol{\beta}_-\| = 0$. -/
theorem tendsto_arcL2Norm_arcInitialState_sub_I_smul_knnBetaNeg
    (a : ∀ n : ℕ, 1 ≤ n → (knnGraph n).Dart) :
    Filter.Tendsto
      (fun n : ℕ ↦
        if h : 1 ≤ n then
          arcL2Norm (knnGraph n) (arcInitialState (knnGraph n) - Complex.I • knnBetaNeg (a n h))
        else 0)
      Filter.atTop (nhds 0) := by
  refine tendsto_sqrt_two_sub_knn_third_term.congr'
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hn1 : 1 ≤ n := by omega
  simp only [hn1, ↓reduceDIte, arcL2Norm_arcInitialState_sub_I_smul_knnBetaNeg_eq hn (a n hn1)]

end ErrorTermLimits

/-! ### 2. Antisymmetry on $\{a, a^{-1}\}$ and Asymptotic Concentration of $\boldsymbol{\beta}_+$ -/

section KnnBetaPlusConcentration

/-- For `2 ≤ n` and any marked arc `a : (knnGraph n).Dart`, the amplitude of $\boldsymbol{\beta}_+$
at the inverse arc $a^{-1}$ is the negation of its amplitude at $a$:
$(\boldsymbol{\beta}_+)_{a^{-1}} = -(\boldsymbol{\beta}_+)_a$. -/
theorem knnBetaPos_apply_symm {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    knnBetaPos a a.symm = -knnBetaPos a a := by
  rw [knnBetaPos_apply_eq hn a a.symm, knnBetaPos_apply_eq hn a a,
    signedBoundary_conjTranspose_knnGraph_mulVec_knnPrincipalEigenvector,
    signedBoundary_conjTranspose_knnGraph_mulVec_knnPrincipalEigenvector,
    groverShift_mul_signedBoundary_conjTranspose_knnGraph_mulVec_principal,
    groverShift_mul_signedBoundary_conjTranspose_knnGraph_mulVec_principal,
    Dart.symm_symm, dart_snd_symm, Dart.fst_symm, singleArcSign_self, singleArcSign_symm,
    knnPrincipalEigenvector_apply, knnPrincipalEigenvector_apply,
    knnPrincipalEigenvectorReal_def a a.fst, knnPrincipalEigenvectorReal_def a a.snd]
  simp only [true_or, or_true, ↓reduceIte]; push_cast; ring

/-- For `3 ≤ n` and any marked arc `a : (knnGraph n).Dart`,
$\|(\boldsymbol{\beta}_+)_a\| < \frac{\sqrt{2n^2 + 6n - 4}}{2n + 1}$. -/
theorem norm_knnBetaPos_apply_self_lt {n : ℕ} (hn : 3 ≤ n) (a : (knnGraph n).Dart) :
    ‖knnBetaPos a a‖ < Real.sqrt (2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4) / (2 * (n : ℝ) + 1) := by
  rw [knnBetaPos_apply_self (by omega), Complex.norm_real, Real.norm_eq_abs]
  exact abs_knnBetaPlusMarkedVal_lt hn

/-- As $n \to \infty$, for any sequence of marked arcs $a_n$ on $K_{n,n}$,
$\lim_{n \to \infty} \|(\boldsymbol{\beta}_+)_{a_n}\| = \frac{1}{\sqrt{2}}$. -/
theorem tendsto_norm_knnBetaPos_self (a : ∀ n : ℕ, 1 ≤ n → (knnGraph n).Dart) :
    Filter.Tendsto
      (fun n : ℕ ↦ if h : 1 ≤ n then ‖knnBetaPos (a n h) (a n h)‖ else 0)
      Filter.atTop (nhds (1 / Real.sqrt 2)) := by
  refine tendsto_abs_knnBetaPlusMarkedVal.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hn1 : 1 ≤ n := by omega
  simp only [hn1, ↓reduceDIte, knnBetaPos_apply_self hn, Complex.norm_real, Real.norm_eq_abs]

/-- For `2 ≤ n` and any `a : (knnGraph n).Dart`,
$\|(\boldsymbol{\beta}_+)_a\|^2 = |\mathrm{knnBetaPlusMarkedVal}(n)|^2$. -/
theorem norm_sq_knnBetaPos_apply_self {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    ‖knnBetaPos a a‖ ^ 2 = |knnBetaPlusMarkedVal n| ^ 2 := by
  rw [knnBetaPos_apply_self hn, Complex.norm_real, Real.norm_eq_abs]

/-- For `2 ≤ n` and any `a : (knnGraph n).Dart`,
$\|(\boldsymbol{\beta}_+)_{a^{-1}}\|^2 = |\mathrm{knnBetaPlusMarkedVal}(n)|^2$. -/
theorem norm_sq_knnBetaPos_apply_symm {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    ‖knnBetaPos a a.symm‖ ^ 2 = |knnBetaPlusMarkedVal n| ^ 2 := by
  rw [knnBetaPos_apply_symm hn, norm_neg, norm_sq_knnBetaPos_apply_self hn]

/-- As $n \to \infty$, for any sequence of marked arcs $a_n$ on $K_{n,n}$,
$\lim_{n \to \infty} \|(\boldsymbol{\beta}_+)_{a_n}\|^2 = \frac{1}{2}$. -/
theorem tendsto_norm_sq_knnBetaPos_self (a : ∀ n : ℕ, 1 ≤ n → (knnGraph n).Dart) :
    Filter.Tendsto
      (fun n : ℕ ↦ if h : 1 ≤ n then ‖knnBetaPos (a n h) (a n h)‖ ^ 2 else 0)
      Filter.atTop (nhds (1 / 2)) := by
  refine tendsto_sq_knnBetaPlusMarkedVal.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hn1 : 1 ≤ n := by omega
  simp only [hn1, ↓reduceDIte, norm_sq_knnBetaPos_apply_self hn]

/-- As $n \to \infty$, for any sequence of marked arcs $a_n$ on $K_{n,n}$,
$\lim_{n \to \infty} \|(\boldsymbol{\beta}_+)_{a_n^{-1}}\|^2 = \frac{1}{2}$. -/
theorem tendsto_norm_sq_knnBetaPos_symm (a : ∀ n : ℕ, 1 ≤ n → (knnGraph n).Dart) :
    Filter.Tendsto
      (fun n : ℕ ↦ if h : 1 ≤ n then ‖knnBetaPos (a n h) (a n h).symm‖ ^ 2 else 0)
      Filter.atTop (nhds (1 / 2)) := by
  refine tendsto_sq_knnBetaPlusMarkedVal.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hn1 : 1 ≤ n := by omega
  simp only [hn1, ↓reduceDIte, norm_sq_knnBetaPos_apply_symm hn]

/-- As $n \to \infty$, for any sequence of marked arcs $a_n$ and test arcs $z_n$ on $K_{n,n}$
eventually satisfying $z_n \in \{a_n, a_n^{-1}\}$,
$\lim_{n \to \infty} \|(\boldsymbol{\beta}_+)_{z_n}\|^2 = \frac{1}{2}$. -/
theorem tendsto_norm_sq_knnBetaPos_mem_pair
    (a z : ∀ n : ℕ, 1 ≤ n → (knnGraph n).Dart)
    (hmem : ∀ᶠ n : ℕ in Filter.atTop, ∀ h : 1 ≤ n, z n h = a n h ∨ z n h = (a n h).symm) :
    Filter.Tendsto
      (fun n : ℕ ↦ if h : 1 ≤ n then ‖knnBetaPos (a n h) (z n h)‖ ^ 2 else 0)
      Filter.atTop (nhds (1 / 2)) := by
  refine tendsto_sq_knnBetaPlusMarkedVal.congr' ?_
  filter_upwards [hmem, Filter.eventually_ge_atTop 2] with n hmem_n hn
  have hn1 : 1 ≤ n := by omega
  simp only [hn1, ↓reduceDIte]
  rcases hmem_n hn1 with hza | hzas
  · rw [hza, norm_sq_knnBetaPos_apply_self hn]
  · rw [hzas, norm_sq_knnBetaPos_apply_symm hn]

/-- For `2 ≤ n` and any marked arc `a : (knnGraph n).Dart`,
$\sum_{z \in \mathcal{A}(K_{n,n}) \setminus \{a, a^{-1}\}} \|(\boldsymbol{\beta}_+)_z\|^2 =
1 - 2 |(\boldsymbol{\beta}_+)_a|^2$. -/
theorem sum_norm_sq_knnBetaPos_compl_pair {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    (∑ z ∈ Finset.univ.filter (fun z : (knnGraph n).Dart ↦ z ≠ a ∧ z ≠ a.symm),
      ‖knnBetaPos a z‖ ^ 2) = 1 - 2 * |knnBetaPlusMarkedVal n| ^ 2 := by
  have htot := sum_norm_sq_knnBetaPos_eq_one hn a
  have hne : a.symm ≠ a := Dart.symm_ne a
  have hfilt : Finset.univ.filter (fun z : (knnGraph n).Dart ↦ z ≠ a ∧ z ≠ a.symm) =
      (Finset.univ.erase a).erase a.symm := by ext z; simp [and_comm]
  rw [hfilt]
  have h1 : (∑ z ∈ (Finset.univ.erase a).erase a.symm, ‖knnBetaPos a z‖ ^ 2) +
      ‖knnBetaPos a a.symm‖ ^ 2 = ∑ z ∈ Finset.univ.erase a, ‖knnBetaPos a z‖ ^ 2 :=
    Finset.sum_erase_add (Finset.univ.erase a) (fun z ↦ ‖knnBetaPos a z‖ ^ 2)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a.symm⟩)
  have h2 : (∑ z ∈ Finset.univ.erase a, ‖knnBetaPos a z‖ ^ 2) + ‖knnBetaPos a a‖ ^ 2 =
      ∑ z : (knnGraph n).Dart, ‖knnBetaPos a z‖ ^ 2 :=
    Finset.sum_erase_add Finset.univ (fun z ↦ ‖knnBetaPos a z‖ ^ 2) (Finset.mem_univ a)
  rw [htot, norm_sq_knnBetaPos_apply_self hn] at h2
  rw [norm_sq_knnBetaPos_apply_symm hn] at h1
  linarith

/-- As $n \to \infty$, for any sequence of marked arcs $a_n$ on $K_{n,n}$, the total squared
amplitude outside $\{a_n, a_n^{-1}\}$ converges to $0$:
$\lim_{n \to \infty} \sum_{z \notin \{a_n, a_n^{-1}\}} \|(\boldsymbol{\beta}_+)_z\|^2 = 0$. -/
theorem tendsto_sum_norm_sq_knnBetaPos_compl_pair
    (a : ∀ n : ℕ, 1 ≤ n → (knnGraph n).Dart) :
    Filter.Tendsto
      (fun n : ℕ ↦
        if h : 1 ≤ n then
          ∑ z ∈ Finset.univ.filter (fun z : (knnGraph n).Dart ↦ z ≠ a n h ∧ z ≠ (a n h).symm),
            ‖knnBetaPos (a n h) z‖ ^ 2
        else 0)
      Filter.atTop (nhds 0) := by
  have hub : Filter.Tendsto (fun n : ℕ ↦ 1 - 2 * |knnBetaPlusMarkedVal n| ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_sq_knnBetaPlusMarkedVal)
  refine hub.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hn1 : 1 ≤ n := by omega
  simp only [hn1, ↓reduceDIte, sum_norm_sq_knnBetaPos_compl_pair hn (a n hn1)]

/-- For `2 ≤ n` and any arc `z : (knnGraph n).Dart` with `z ≠ a` and `z ≠ a.symm`,
$\|(\boldsymbol{\beta}_+)_z\|^2 \le 1 - 2 |(\boldsymbol{\beta}_+)_a|^2$. -/
theorem norm_sq_knnBetaPos_le_of_ne {n : ℕ} (hn : 2 ≤ n) {a z : (knnGraph n).Dart}
    (hza : z ≠ a) (hzas : z ≠ a.symm) :
    ‖knnBetaPos a z‖ ^ 2 ≤ 1 - 2 * |knnBetaPlusMarkedVal n| ^ 2 := by
  rw [← sum_norm_sq_knnBetaPos_compl_pair hn a]
  exact Finset.single_le_sum (fun w _ ↦ sq_nonneg ‖knnBetaPos a w‖) (by simp [hza, hzas])

/-- As $n \to \infty$, for any sequence of marked arcs $a_n$ and test arcs $z_n$ on $K_{n,n}$
eventually satisfying $z_n \notin \{a_n, a_n^{-1}\}$ (which holds non-vacuously for all $n \ge 2$,
where $|\mathcal{A}(K_{n,n})| = 2n^2 \ge 8$),
$\lim_{n \to \infty} \|(\boldsymbol{\beta}_+)_{z_n}\|^2 = 0$. -/
theorem tendsto_norm_sq_knnBetaPos_of_ne
    (a z : ∀ n : ℕ, 1 ≤ n → (knnGraph n).Dart)
    (hne : ∀ᶠ n : ℕ in Filter.atTop, ∀ h : 1 ≤ n, z n h ≠ a n h ∧ z n h ≠ (a n h).symm) :
    Filter.Tendsto
      (fun n : ℕ ↦ if h : 1 ≤ n then ‖knnBetaPos (a n h) (z n h)‖ ^ 2 else 0)
      Filter.atTop (nhds 0) := by
  have hub : Filter.Tendsto (fun n : ℕ ↦ 1 - 2 * |knnBetaPlusMarkedVal n| ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_sq_knnBetaPlusMarkedVal)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Filter.Eventually.of_forall fun n ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) ?_
  filter_upwards [hne, Filter.eventually_ge_atTop 2] with n hne_n hn
  have hn1 : 1 ≤ n := by omega
  simp only [hn1, ↓reduceDIte]
  exact norm_sq_knnBetaPos_le_of_ne hn (hne_n hn1).1 (hne_n hn1).2

/-- Unified two-branch formulation of asymptotic concentration: for arbitrary sequences of marked
arcs $a_n$ and test arcs $z_n$ on $K_{n,n}$, the difference between
$\|(\boldsymbol{\beta}_+)_{z_n}\|^2$ and the two-branch target
`if z_n ∈ {a_n, a_n.symm} then 1/2 else 0` converges to $0$ as $n \to \infty$. -/
theorem tendsto_sub_norm_sq_knnBetaPos_ite
    (a z : ∀ n : ℕ, 1 ≤ n → (knnGraph n).Dart) :
    Filter.Tendsto
      (fun n : ℕ ↦
        if h : 1 ≤ n then
          ‖knnBetaPos (a n h) (z n h)‖ ^ 2 -
            if z n h = a n h ∨ z n h = (a n h).symm then (1 / 2 : ℝ) else 0
        else 0)
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ |(|knnBetaPlusMarkedVal n| ^ 2 - 1 / 2)|)
      Filter.atTop (nhds 0) := by
    simpa [sub_self, abs_zero] using
      (tendsto_sq_knnBetaPlusMarkedVal.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))).abs
  have h2 : Filter.Tendsto (fun n : ℕ ↦ |1 - 2 * |knnBetaPlusMarkedVal n| ^ 2|)
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ 1 - 2 * |knnBetaPlusMarkedVal n| ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_sq_knnBetaPlusMarkedVal)
    simpa [abs_zero] using hsub.abs
  have hub : Filter.Tendsto
      (fun n : ℕ ↦
        |(|knnBetaPlusMarkedVal n| ^ 2 - 1 / 2)| + |1 - 2 * |knnBetaPlusMarkedVal n| ^ 2|)
      Filter.atTop (nhds 0) := by simpa using h1.add h2
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩))
  have hn1 : 1 ≤ n := by omega
  simp only [hn1, ↓reduceDIte, Real.norm_eq_abs]
  by_cases hmem : z n hn1 = a n hn1 ∨ z n hn1 = (a n hn1).symm
  · simp only [hmem, ↓reduceIte]
    have heq : ‖knnBetaPos (a n hn1) (z n hn1)‖ ^ 2 = |knnBetaPlusMarkedVal n| ^ 2 := by
      rcases hmem with hza | hzas
      · rw [hza, norm_sq_knnBetaPos_apply_self hn]
      · rw [hzas, norm_sq_knnBetaPos_apply_symm hn]
    rw [heq]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · simp only [hmem, ↓reduceIte, sub_zero]
    rcases not_or.mp hmem with ⟨hza, hzas⟩
    have hle := norm_sq_knnBetaPos_le_of_ne hn hza hzas
    have hnn : 0 ≤ ‖knnBetaPos (a n hn1) (z n hn1)‖ ^ 2 := sq_nonneg _
    rw [abs_of_nonneg hnn]
    exact le_trans (le_trans hle (le_abs_self _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- Concrete non-vacuity witness for `tendsto_norm_sq_knnBetaPos_of_ne`: exhibits explicit sequences
of marked arcs $a_n$ and test arcs $z_n$ on $K_{n,n}$ (`Sum.inl 0 → Sum.inr 0` vs
`Sum.inl 0 → Sum.inr 1` for $n \ge 2$) satisfying $z_n \notin \{a_n, a_n^{-1}\}$ for all $n \ge 2$
and hence $\lim_{n \to \infty} \|(\boldsymbol{\beta}_+)_{z_n}\|^2 = 0$. -/
theorem exists_dart_seq_knnBetaPos_of_ne_tendsto_zero :
    ∃ a z : ∀ n : ℕ, 1 ≤ n → (knnGraph n).Dart,
      (∀ᶠ n : ℕ in Filter.atTop, ∀ h : 1 ≤ n, z n h ≠ a n h ∧ z n h ≠ (a n h).symm) ∧
        Filter.Tendsto
          (fun n : ℕ ↦ if h : 1 ≤ n then ‖knnBetaPos (a n h) (z n h)‖ ^ 2 else 0)
          Filter.atTop (nhds 0) := by
  let a : ∀ n : ℕ, 1 ≤ n → (knnGraph n).Dart := fun n h ↦
    ⟨(Sum.inl ⟨0, h⟩, Sum.inr ⟨0, h⟩), by simp⟩
  let z : ∀ n : ℕ, 1 ≤ n → (knnGraph n).Dart := fun n h ↦
    if h2 : 2 ≤ n then ⟨(Sum.inl ⟨0, h⟩, Sum.inr ⟨1, h2⟩), by simp⟩
    else ⟨(Sum.inl ⟨0, h⟩, Sum.inr ⟨0, h⟩), by simp⟩
  have hne : ∀ᶠ n : ℕ in Filter.atTop, ∀ h : 1 ≤ n, z n h ≠ a n h ∧ z n h ≠ (a n h).symm := by
    refine Filter.eventually_atTop.mpr ⟨2, fun n hn h ↦ ?_⟩
    dsimp only [a, z]
    simp only [hn, ↓reduceDIte]
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hs := congrArg (fun d : (knnGraph n).Dart ↦ d.snd) heq
      simp at hs
    · have hf := congrArg (fun d : (knnGraph n).Dart ↦ d.fst) heq
      simp at hf
  exact ⟨a, z, hne, tendsto_norm_sq_knnBetaPos_of_ne a z hne⟩

end KnnBetaPlusConcentration

end Papers.arxiv_2604_19134
