module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Jorge
   Rivera-Noriega, "A class of non-cylindrical domains for parabolic equations",
   arXiv:2601.12609, https://arxiv.org/abs/2601.12609. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12609.ParabolicMetric
import Mathlib.Analysis.Real.Sqrt
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# $\mathrm{Lip}(1, 1/2)$ Functions and the Parabolic Implicit Function Theorem

Formalization under standard Lean axioms of Section 2.2 of
Alberto Domínguez Corella and Jorge Rivera-Noriega,
*"A class of non-cylindrical domains for parabolic equations"* (`arXiv:2601.12609`),
developing $\mathrm{Lip}(1, 1/2)$ mappings, the parabolic bi-Lipschitz open-image theorem,
the parabolic implicit function theorem, and a concrete non-$C^1$ witness.

## Main declarations

* `Papers.arxiv_2601_12609.IsLipOneHalfOn`, `isLipOneHalfOn_iff`,
  `isLipOneHalfOn_iff_exists_parabolicDist_bound`, and `IsLipOneHalfOn.continuousOn`:
  $\mathrm{Lip}(1, 1/2)$ regularity, its equivalence with Lipschitz continuity in the parabolic
  metric, and continuity in the Euclidean product topology.
* `Papers.arxiv_2601_12609.parabolic_biLipschitz_bijection_open_image`: bi-Lipschitz maps in the
  parabolic metric on open subsets of $\dot{\mathbb{R}}^{m+1}$ are bijections onto open sets with
  bi-Lipschitz inverses.
* `Papers.arxiv_2601_12609.parabolic_implicitFunctionTheorem`: implicit function theorem for
  $\mathrm{Lip}(1, 1/2)$ maps.
* `Papers.arxiv_2601_12609.parabolic_implicitFunctionTheorem_witness` and
  `parabolic_implicitFunctionTheorem_witness_not_lipschitz_in_time`: concrete non-$C^1$
  $\mathrm{Lip}(1, 1/2)$ witness at the origin.

## Source correspondence

* Section 2.2 (`Lip(1,1/2)–type functions and their version of the implicit function theorem`):
  - Definition 3: `IsLipOneHalfOn`, `isLipOneHalfOn_iff`,
    `isLipOneHalfOn_iff_exists_parabolicDist_bound`, `IsLipOneHalfOn.continuousOn`.
  - Theorem 4: `parabolic_biLipschitz_bijection_open_image`.
  - Theorem 5: `parabolic_implicitFunctionTheorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12609

/-! ### $\mathrm{Lip}(1, 1/2)$ functions and the bi-Lipschitz open-image theorem -/

/-- A function $f : \dot{\mathbb{R}}^{n+1} \to E$ is of type $\mathrm{Lip}(1, 1/2)$ on a set $U$
if there exists $M > 0$ such that $\|f(t, x) - f(s, y)\| \le M(|t - s|^{1/2} + \|x - y\|)$ for all
$(t, x), (s, y) \in U$. -/
def IsLipOneHalfOn {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : ℝ × EuclideanSpace ℝ (Fin n) → E) (U : Set (ℝ × EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ M > 0, ∀ p ∈ U, ∀ q ∈ U, ‖f p - f q‖ ≤ M * (Real.sqrt |p.1 - q.1| + ‖p.2 - q.2‖)

/-- Unfolding equivalence for `IsLipOneHalfOn`. -/
theorem isLipOneHalfOn_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × EuclideanSpace ℝ (Fin n) → E} {U : Set (ℝ × EuclideanSpace ℝ (Fin n))} :
    IsLipOneHalfOn f U ↔
      ∃ M > 0, ∀ p ∈ U, ∀ q ∈ U, ‖f p - f q‖ ≤ M * (Real.sqrt |p.1 - q.1| + ‖p.2 - q.2‖) := by
  unfold IsLipOneHalfOn
  rfl

/-- A map is $\mathrm{Lip}(1, 1/2)$ on $U$ if and only if it is Lipschitz on $U$ with respect to
the parabolic metric `parabolicDist`. -/
theorem isLipOneHalfOn_iff_exists_parabolicDist_bound {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × EuclideanSpace ℝ (Fin n) → E} {U : Set (ℝ × EuclideanSpace ℝ (Fin n))} :
    IsLipOneHalfOn f U ↔ ∃ L > 0, ∀ p ∈ U, ∀ q ∈ U, ‖f p - f q‖ ≤ L * parabolicDist p q := by
  constructor
  · rintro ⟨M, hM, hlip⟩
    refine ⟨2 * M, by positivity, fun p hp q hq ↦ ?_⟩
    have hcomp := (parabolicNorm_comparability (p - q)).1
    simp only [Prod.fst_sub, Prod.snd_sub] at hcomp
    rw [parabolicDist_def]
    calc ‖f p - f q‖ ≤ M * (Real.sqrt |p.1 - q.1| + ‖p.2 - q.2‖) := hlip p hp q hq
      _ = (2 * M) * ((1 / 2 : ℝ) * (Real.sqrt |p.1 - q.1| + ‖p.2 - q.2‖)) := by ring
      _ ≤ (2 * M) * parabolicNorm (p - q) := by gcongr
  · rintro ⟨L, hL, hlip⟩
    refine ⟨L, hL, fun p hp q hq ↦ ?_⟩
    have hcomp := (parabolicNorm_comparability (p - q)).2
    simp only [Prod.fst_sub, Prod.snd_sub] at hcomp
    have hdist : ‖f p - f q‖ ≤ L * parabolicNorm (p - q) := by
      simpa only [parabolicDist_def] using hlip p hp q hq
    calc ‖f p - f q‖ ≤ L * parabolicNorm (p - q) := hdist
      _ ≤ L * (Real.sqrt |p.1 - q.1| + ‖p.2 - q.2‖) := by gcongr

private lemma continuousOn_of_parabolic_lip {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × EuclideanSpace ℝ (Fin n) → E} {U : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ p ∈ U, ∀ q ∈ U, ‖f p - f q‖ ≤ L * parabolicDist p q) :
    ContinuousOn f U := by
  have htop :
      @ContinuousOn _ _ (parabolicMetricSpace n).toUniformSpace.toTopologicalSpace _ f U →
        ContinuousOn f U := by
    rw [parabolicMetricSpace_toTopologicalSpace_eq n]
    exact id
  refine htop ?_
  rw [@Metric.continuousOn_iff _ _ (parabolicMetricSpace n).toPseudoMetricSpace _]
  intro p hp ε hε
  refine ⟨ε / L, div_pos hε hL, fun q hq hdist ↦ ?_⟩
  rw [dist_eq_norm]
  calc ‖f q - f p‖ ≤ L * parabolicDist q p := hlip q hq p hp
    _ < L * (ε / L) := by gcongr; exact hdist
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Any $\mathrm{Lip}(1, 1/2)$ map on $U$ is continuous on $U$ in the standard Euclidean product
topology. -/
theorem IsLipOneHalfOn.continuousOn {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × EuclideanSpace ℝ (Fin n) → E} {U : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hf : IsLipOneHalfOn f U) : ContinuousOn f U := by
  obtain ⟨L, hL, hlip⟩ := isLipOneHalfOn_iff_exists_parabolicDist_bound.mp hf
  exact continuousOn_of_parabolic_lip hL hlip

/-- A bi-Lipschitz map with respect to the parabolic norm on an open subset
$U \subset \dot{\mathbb{R}}^{m+1}$ is a bijection onto an open image $f(U)$ with bi-Lipschitz
inverse. -/
theorem parabolic_biLipschitz_bijection_open_image {m : ℕ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {f : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m)}
    {M K : ℝ} (hM : 0 < M) (hK : 0 < K)
    (hupper : ∀ α ∈ U, ∀ β ∈ U, parabolicNorm (f α - f β) ≤ M * parabolicNorm (α - β))
    (hlower : ∀ α ∈ U, ∀ β ∈ U, K * parabolicNorm (α - β) ≤ parabolicNorm (f α - f β)) :
    Set.BijOn f U (f '' U) ∧ IsOpen (f '' U) ∧
      ∃ g : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m),
        Set.MapsTo g (f '' U) U ∧
        Set.LeftInvOn g f U ∧
        Set.RightInvOn g f (f '' U) ∧
        (∀ α' ∈ f '' U, ∀ β' ∈ f '' U,
          parabolicNorm (g α' - g β') ≤ K⁻¹ * parabolicNorm (α' - β')) ∧
        (∀ α' ∈ f '' U, ∀ β' ∈ f '' U,
          M⁻¹ * parabolicNorm (α' - β') ≤ parabolicNorm (g α' - g β')) := by
  have hinj : Set.InjOn f U := by
    intro α hα β hβ hfab
    have h0 : K * parabolicNorm (α - β) ≤ 0 := by
      calc K * parabolicNorm (α - β) ≤ parabolicNorm (f α - f β) := hlower α hα β hβ
        _ = 0 := by simp [hfab]
    have hnorm0 : parabolicNorm (α - β) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h0 hK) (parabolicNorm_nonneg _)
    exact sub_eq_zero.mp ((parabolicNorm_eq_zero_iff _).mp hnorm0)
  have hbij : Set.BijOn f U (f '' U) :=
    ⟨Set.mapsTo_image f U, hinj, Set.surjOn_image f U⟩
  have hcont : ContinuousOn f U := by
    have htop :
        @ContinuousOn _ _ (parabolicMetricSpace m).toUniformSpace.toTopologicalSpace
          (parabolicMetricSpace m).toUniformSpace.toTopologicalSpace f U → ContinuousOn f U := by
      rw [parabolicMetricSpace_toTopologicalSpace_eq m]
      exact id
    refine htop ?_
    rw [@Metric.continuousOn_iff _ _ (parabolicMetricSpace m).toPseudoMetricSpace
      (parabolicMetricSpace m).toPseudoMetricSpace]
    intro α hα ε hε
    refine ⟨ε / M, div_pos hε hM, fun β hβ hdist ↦ ?_⟩
    change parabolicDist (f β) (f α) < ε
    change parabolicDist β α < ε / M at hdist
    rw [parabolicDist_def] at hdist ⊢
    calc parabolicNorm (f β - f α) ≤ M * parabolicNorm (β - α) := hupper β hβ α hα
      _ < M * (ε / M) := by gcongr
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have hopen : IsOpen (f '' U) :=
    IsOpen.image_of_continuousOn_of_injOn (E := ℝ × EuclideanSpace ℝ (Fin m))
      (F := ℝ × EuclideanSpace ℝ (Fin m)) hU hcont hinj rfl
  classical
  let g : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m) :=
    fun α' ↦ if h : α' ∈ f '' U then h.choose else 0
  have hg_mem : ∀ {α' : ℝ × EuclideanSpace ℝ (Fin m)}, α' ∈ f '' U → g α' ∈ U := by
    intro α' hα'
    simp only [g, dite_eq_left hα']
    exact hα'.choose_spec.1
  have hg_right : ∀ {α' : ℝ × EuclideanSpace ℝ (Fin m)}, α' ∈ f '' U → f (g α') = α' := by
    intro α' hα'
    simp only [g, dite_eq_left hα']
    exact hα'.choose_spec.2
  have hg_left : ∀ {α : ℝ × EuclideanSpace ℝ (Fin m)}, α ∈ U → g (f α) = α := by
    intro α hα
    have hfa : f α ∈ f '' U := ⟨α, hα, rfl⟩
    exact hinj (hg_mem hfa) hα (hg_right hfa)
  refine ⟨hbij, hopen, g, fun _ hα' ↦ hg_mem hα', fun _ hα ↦ hg_left hα,
    fun _ hα' ↦ hg_right hα', ?_, ?_⟩
  · intro α' hα' β' hβ'
    calc parabolicNorm (g α' - g β')
        = K⁻¹ * (K * parabolicNorm (g α' - g β')) := by field_simp
      _ ≤ K⁻¹ * parabolicNorm (f (g α') - f (g β')) := by
          gcongr
          exact hlower (g α') (hg_mem hα') (g β') (hg_mem hβ')
      _ = K⁻¹ * parabolicNorm (α' - β') := by rw [hg_right hα', hg_right hβ']
  · intro α' hα' β' hβ'
    calc M⁻¹ * parabolicNorm (α' - β')
        = M⁻¹ * parabolicNorm (f (g α') - f (g β')) := by rw [hg_right hα', hg_right hβ']
      _ ≤ M⁻¹ * (M * parabolicNorm (g α' - g β')) := by
          gcongr
          exact hupper (g α') (hg_mem hα') (g β') (hg_mem hβ')
      _ = parabolicNorm (g α' - g β') := by field_simp

/-! ### Parabolic implicit function theorem -/

private noncomputable def appendVec {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (m + n)) :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp x) (WithLp.ofLp y))

private noncomputable def leftVec {m n : ℕ} (v : EuclideanSpace ℝ (Fin (m + n))) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ v (Fin.castAdd n i))

private noncomputable def rightVec {m n : ℕ} (v : EuclideanSpace ℝ (Fin (m + n))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ v (Fin.natAdd m j))

private lemma appendVec_left_right {m n : ℕ} (v : EuclideanSpace ℝ (Fin (m + n))) :
    appendVec (leftVec v) (rightVec v) = v := by
  ext k
  refine Fin.addCases ?_ ?_ k
  · intro i
    simp [appendVec, leftVec]
  · intro j
    simp [appendVec, rightVec]

private lemma leftVec_appendVec {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    leftVec (appendVec x y) = x := by
  ext i
  simp [appendVec, leftVec]

private lemma rightVec_appendVec {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    rightVec (appendVec x y) = y := by
  ext j
  simp [appendVec, rightVec]

private lemma appendVec_sub {m n : ℕ} (x z : EuclideanSpace ℝ (Fin m))
    (y w : EuclideanSpace ℝ (Fin n)) :
    appendVec x y - appendVec z w = appendVec (x - z) (y - w) := by
  ext k
  refine Fin.addCases ?_ ?_ k
  · intro i
    simp [appendVec]
  · intro j
    simp [appendVec]

private lemma norm_appendVec_sq {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖appendVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, appendVec]
  rw [Fin.sum_univ_add]
  simp

private lemma norm_appendVec_le {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖appendVec x y‖ ≤ ‖x‖ + ‖y‖ := by
  have hsq : ‖appendVec x y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    rw [norm_appendVec_sq]
    nlinarith [norm_nonneg x, norm_nonneg y]
  nlinarith [norm_nonneg (appendVec x y), norm_nonneg x, norm_nonneg y]

private lemma le_norm_appendVec_left {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ‖appendVec x y‖ := by
  have hsq : ‖x‖ ^ 2 ≤ ‖appendVec x y‖ ^ 2 := by
    rw [norm_appendVec_sq]
    linarith [sq_nonneg ‖y‖]
  nlinarith [norm_nonneg x, norm_nonneg (appendVec x y)]

private lemma le_norm_appendVec_right {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ ‖appendVec x y‖ := by
  have hsq : ‖y‖ ^ 2 ≤ ‖appendVec x y‖ ^ 2 := by
    rw [norm_appendVec_sq]
    linarith [sq_nonneg ‖x‖]
  nlinarith [norm_nonneg y, norm_nonneg (appendVec x y)]

private lemma add_le_two_mul_norm_appendVec {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ + ‖y‖ ≤ 2 * ‖appendVec x y‖ := by
  linarith [le_norm_appendVec_left x y, le_norm_appendVec_right x y]

private noncomputable def prodAppendHomeomorph (m n : ℕ) :
    ((ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n)) ≃ₜ
      (ℝ × EuclideanSpace ℝ (Fin (m + n))) where
  toFun q := (q.1.1, appendVec q.1.2 q.2)
  invFun p := ((p.1, leftVec p.2), rightVec p.2)
  left_inv q := by
    ext
    · rfl
    · exact congrFun (congrArg WithLp.ofLp (leftVec_appendVec q.1.2 q.2)) _
    · exact congrFun (congrArg WithLp.ofLp (rightVec_appendVec q.1.2 q.2)) _
  right_inv p := by
    ext
    · rfl
    · exact congrFun (congrArg WithLp.ofLp (appendVec_left_right p.2)) _
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro q ε hε
    refine ⟨ε / 2, half_pos hε, fun q' hq' ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hq'
    obtain ⟨hq1, hq2⟩ := hq'
    rw [Prod.dist_eq, max_lt_iff] at hq1
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨lt_trans hq1.1 (half_lt_self hε), ?_⟩
    rw [dist_eq_norm, appendVec_sub]
    calc ‖appendVec (q'.1.2 - q.1.2) (q'.2 - q.2)‖
        ≤ ‖q'.1.2 - q.1.2‖ + ‖q'.2 - q.2‖ := norm_appendVec_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hq1.2 hq2
      _ = ε := add_halves ε
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro p ε hε
    refine ⟨ε, hε, fun p' hp' ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hp'
    obtain ⟨hp1, hp2⟩ := hp'
    have hsub : appendVec (leftVec p'.2 - leftVec p.2) (rightVec p'.2 - rightVec p.2) =
        p'.2 - p.2 := by
      rw [← appendVec_sub, appendVec_left_right, appendVec_left_right]
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    refine ⟨⟨hp1, ?_⟩, ?_⟩
    · rw [dist_eq_norm]
      calc ‖leftVec p'.2 - leftVec p.2‖
          ≤ ‖appendVec (leftVec p'.2 - leftVec p.2) (rightVec p'.2 - rightVec p.2)‖ :=
            le_norm_appendVec_left _ _
        _ = ‖p'.2 - p.2‖ := by rw [hsub]
        _ < ε := hp2
    · rw [dist_eq_norm]
      calc ‖rightVec p'.2 - rightVec p.2‖
          ≤ ‖appendVec (leftVec p'.2 - leftVec p.2) (rightVec p'.2 - rightVec p.2)‖ :=
            le_norm_appendVec_right _ _
        _ = ‖p'.2 - p.2‖ := by rw [hsub]
        _ < ε := hp2

/-- Implicit function theorem for $\mathrm{Lip}(1, 1/2)$ functions: if
$f : \dot{U}_m \times U_n \to \mathbb{R}^n$ is $\mathrm{Lip}(1, 1/2)$, vanishes at $(a, b)$, and
is uniformly bi-Lipschitz in the spatial $U_n$-variable, then near $a$ the zero locus
$\{f = 0\}$ is uniquely the graph of a $\mathrm{Lip}(1, 1/2)$ function $\varphi : V_m \to U_n$. -/
theorem parabolic_implicitFunctionTheorem {m n : ℕ}
    {U_m : Set (ℝ × EuclideanSpace ℝ (Fin m))}
    {U_n : Set (EuclideanSpace ℝ (Fin n))}
    (hU_m : IsOpen U_m) (hU_n : IsOpen U_n)
    {a : ℝ × EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ U_m) (hb : b ∈ U_n)
    {f : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    (hfab : f (a, b) = 0)
    {M K : ℝ} (hM : 0 < M) (hK : 0 < K)
    (hlip : ∀ t x y s z w, (t, x) ∈ U_m → y ∈ U_n → (s, z) ∈ U_m → w ∈ U_n →
      ‖f ((t, x), y) - f ((s, z), w)‖ ≤ M * (‖x - z‖ + Real.sqrt |t - s| + ‖y - w‖))
    (hnondeg : ∀ t x y w, (t, x) ∈ U_m → y ∈ U_n → w ∈ U_n →
      K * ‖y - w‖ ≤ ‖f ((t, x), y) - f ((t, x), w)‖) :
    ∃ (V_m : Set (ℝ × EuclideanSpace ℝ (Fin m)))
      (φ : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)),
      IsOpen V_m ∧ a ∈ V_m ∧ V_m ⊆ U_m ∧
      (∀ p ∈ V_m, φ p ∈ U_n) ∧
      IsLipOneHalfOn φ V_m ∧
      {(p, y) : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n) |
        p ∈ V_m ∧ y ∈ U_n ∧ f (p, y) = 0} = {(p, φ p) | p ∈ V_m} ∧
      (∀ φ' : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n),
        (∀ p ∈ V_m, φ' p ∈ U_n ∧ f (p, φ' p) = 0) → ∀ p ∈ V_m, φ' p = φ p) := by
  let e := prodAppendHomeomorph m n
  let U : Set (ℝ × EuclideanSpace ℝ (Fin (m + n))) := e '' (U_m ×ˢ U_n)
  have hU : IsOpen U := (e.isOpenMap _ (hU_m.prod hU_n))
  let ε : ℝ := (2 * M)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hMε : M * ε = 1 / 2 := by
    simp only [ε]
    field_simp
  let g0 : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n) →
      (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n) :=
    fun q ↦ (q.1, ε • f q)
  let g : ℝ × EuclideanSpace ℝ (Fin (m + n)) → ℝ × EuclideanSpace ℝ (Fin (m + n)) :=
    e ∘ g0 ∘ e.symm
  have he_sub : ∀ (q1 q2 : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n)),
      e q1 - e q2 = (q1.1.1 - q2.1.1, appendVec (q1.1.2 - q2.1.2) (q1.2 - q2.2)) := by
    intro q1 q2
    ext
    · rfl
    · exact congrFun (congrArg WithLp.ofLp (appendVec_sub q1.1.2 q2.1.2 q1.2 q2.2)) _
  let Mg : ℝ := 4 * (1 + ε * M)
  have hMg : 0 < Mg := by positivity
  let Kg : ℝ := (1 / 4 : ℝ) * min (1 - ε * M) (ε * K)
  have hKg : 0 < Kg := by
    have h1 : 0 < 1 - ε * M := by linarith [show ε * M = 1 / 2 by linarith]
    have h2 : 0 < ε * K := mul_pos hε hK
    positivity
  have hupper_g : ∀ α ∈ U, ∀ β ∈ U,
      parabolicNorm (g α - g β) ≤ Mg * parabolicNorm (α - β) := by
    rintro _ ⟨⟨⟨t, x⟩, y⟩, ⟨htx, hy⟩, rfl⟩ _ ⟨⟨⟨s, z⟩, w⟩, ⟨hsz, hw⟩, rfl⟩
    have hgα : g (e ((t, x), y)) = e ((t, x), ε • f ((t, x), y)) := by
      simp [g, g0]
    have hgβ : g (e ((s, z), w)) = e ((s, z), ε • f ((s, z), w)) := by
      simp [g, g0]
    rw [hgα, hgβ, he_sub, he_sub]
    have hcomp1 := (parabolicNorm_comparability
      (t - s, appendVec (x - z) (ε • f ((t, x), y) - ε • f ((s, z), w)))).2
    have hcomp2 := (parabolicNorm_comparability (t - s, appendVec (x - z) (y - w))).1
    have hlip_f := hlip t x y s z w htx hy hsz hw
    have happ1 : ‖appendVec (x - z) (ε • f ((t, x), y) - ε • f ((s, z), w))‖ ≤
        ‖x - z‖ + ε * ‖f ((t, x), y) - f ((s, z), w)‖ := by
      rw [← smul_sub]
      calc ‖appendVec (x - z) (ε • (f ((t, x), y) - f ((s, z), w)))‖
          ≤ ‖x - z‖ + ‖ε • (f ((t, x), y) - f ((s, z), w))‖ := norm_appendVec_le _ _
        _ = ‖x - z‖ + ε * ‖f ((t, x), y) - f ((s, z), w)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have happ2 : ‖x - z‖ + ‖y - w‖ ≤ 2 * ‖appendVec (x - z) (y - w)‖ :=
      add_le_two_mul_norm_appendVec _ _
    have hstep1 : Real.sqrt |t - s| + ‖x - z‖ + ε * ‖f ((t, x), y) - f ((s, z), w)‖ ≤
        (1 + ε * M) * (Real.sqrt |t - s| + ‖x - z‖ + ‖y - w‖) := by
      nlinarith [Real.sqrt_nonneg |t - s|, norm_nonneg (x - z), norm_nonneg (y - w)]
    have hstep2 : Real.sqrt |t - s| + ‖x - z‖ + ‖y - w‖ ≤
        2 * (Real.sqrt |t - s| + ‖appendVec (x - z) (y - w)‖) := by
      linarith [Real.sqrt_nonneg |t - s|]
    change parabolicNorm (t - s, appendVec (x - z) (ε • f ((t, x), y) - ε • f ((s, z), w))) ≤
      Mg * parabolicNorm (t - s, appendVec (x - z) (y - w))
    calc parabolicNorm (t - s, appendVec (x - z) (ε • f ((t, x), y) - ε • f ((s, z), w)))
        ≤ Real.sqrt |t - s| + ‖appendVec (x - z) (ε • f ((t, x), y) - ε • f ((s, z), w))‖ :=
          hcomp1
      _ ≤ Real.sqrt |t - s| + ‖x - z‖ + ε * ‖f ((t, x), y) - f ((s, z), w)‖ := by linarith
      _ ≤ (1 + ε * M) * (Real.sqrt |t - s| + ‖x - z‖ + ‖y - w‖) := hstep1
      _ ≤ (1 + ε * M) * (2 * (Real.sqrt |t - s| + ‖appendVec (x - z) (y - w)‖)) := by
          gcongr
      _ = Mg * ((1 / 2 : ℝ) * (Real.sqrt |t - s| + ‖appendVec (x - z) (y - w)‖)) := by
          simp only [Mg]; ring
      _ ≤ Mg * parabolicNorm (t - s, appendVec (x - z) (y - w)) := by gcongr
  have hlower_g : ∀ α ∈ U, ∀ β ∈ U,
      Kg * parabolicNorm (α - β) ≤ parabolicNorm (g α - g β) := by
    rintro _ ⟨⟨⟨t, x⟩, y⟩, ⟨htx, hy⟩, rfl⟩ _ ⟨⟨⟨s, z⟩, w⟩, ⟨hsz, hw⟩, rfl⟩
    have hgα : g (e ((t, x), y)) = e ((t, x), ε • f ((t, x), y)) := by
      simp [g, g0]
    have hgβ : g (e ((s, z), w)) = e ((s, z), ε • f ((s, z), w)) := by
      simp [g, g0]
    rw [hgα, hgβ, he_sub, he_sub]
    have hcomp1 := (parabolicNorm_comparability
      (t - s, appendVec (x - z) (ε • f ((t, x), y) - ε • f ((s, z), w)))).1
    have hcomp2 := (parabolicNorm_comparability (t - s, appendVec (x - z) (y - w))).2
    have hnondeg_f := hnondeg t x y w htx hy hw
    have hlip_f : ‖f ((t, x), w) - f ((s, z), w)‖ ≤ M * (‖x - z‖ + Real.sqrt |t - s|) := by
      simpa using hlip t x w s z w htx hw hsz hw
    have htri : K * ‖y - w‖ - M * (‖x - z‖ + Real.sqrt |t - s|) ≤
        ‖f ((t, x), y) - f ((s, z), w)‖ := by
      have hsub : f ((t, x), y) - f ((t, x), w) =
          (f ((t, x), y) - f ((s, z), w)) + (f ((s, z), w) - f ((t, x), w)) := by abel
      have h1 : ‖f ((t, x), y) - f ((t, x), w)‖ ≤
          ‖f ((t, x), y) - f ((s, z), w)‖ + ‖f ((t, x), w) - f ((s, z), w)‖ := by
        calc ‖f ((t, x), y) - f ((t, x), w)‖
            = ‖(f ((t, x), y) - f ((s, z), w)) + (f ((s, z), w) - f ((t, x), w))‖ := by rw [hsub]
          _ ≤ ‖f ((t, x), y) - f ((s, z), w)‖ + ‖f ((s, z), w) - f ((t, x), w)‖ :=
              norm_add_le _ _
          _ = ‖f ((t, x), y) - f ((s, z), w)‖ + ‖f ((t, x), w) - f ((s, z), w)‖ := by
              rw [norm_sub_rev (f ((s, z), w)) (f ((t, x), w))]
      linarith
    have happ1 : ‖x - z‖ + ε * ‖f ((t, x), y) - f ((s, z), w)‖ ≤
        2 * ‖appendVec (x - z) (ε • f ((t, x), y) - ε • f ((s, z), w))‖ := by
      rw [← smul_sub]
      calc ‖x - z‖ + ε * ‖f ((t, x), y) - f ((s, z), w)‖
          = ‖x - z‖ + ‖ε • (f ((t, x), y) - f ((s, z), w))‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        _ ≤ 2 * ‖appendVec (x - z) (ε • (f ((t, x), y) - f ((s, z), w)))‖ :=
            add_le_two_mul_norm_appendVec _ _
    have happ2 : ‖appendVec (x - z) (y - w)‖ ≤ ‖x - z‖ + ‖y - w‖ := norm_appendVec_le _ _
    have hcomb : min (1 - ε * M) (ε * K) * (Real.sqrt |t - s| + ‖x - z‖ + ‖y - w‖) ≤
        Real.sqrt |t - s| + ‖x - z‖ + ε * ‖f ((t, x), y) - f ((s, z), w)‖ := by
      have hc1 : min (1 - ε * M) (ε * K) ≤ 1 - ε * M := min_le_left _ _
      have hc2 : min (1 - ε * M) (ε * K) ≤ ε * K := min_le_right _ _
      have hA : min (1 - ε * M) (ε * K) * (Real.sqrt |t - s| + ‖x - z‖) ≤
          (1 - ε * M) * (Real.sqrt |t - s| + ‖x - z‖) := by gcongr
      have hB : min (1 - ε * M) (ε * K) * ‖y - w‖ ≤ ε * K * ‖y - w‖ := by gcongr
      nlinarith [Real.sqrt_nonneg |t - s|, norm_nonneg (x - z), norm_nonneg (y - w)]
    change Kg * parabolicNorm (t - s, appendVec (x - z) (y - w)) ≤
      parabolicNorm (t - s, appendVec (x - z) (ε • f ((t, x), y) - ε • f ((s, z), w)))
    calc Kg * parabolicNorm (t - s, appendVec (x - z) (y - w))
        ≤ Kg * (Real.sqrt |t - s| + ‖appendVec (x - z) (y - w)‖) := by gcongr
      _ ≤ Kg * (Real.sqrt |t - s| + ‖x - z‖ + ‖y - w‖) :=
          mul_le_mul_of_nonneg_left (by linarith [happ2]) hKg.le
      _ = (1 / 4 : ℝ) *
            (min (1 - ε * M) (ε * K) * (Real.sqrt |t - s| + ‖x - z‖ + ‖y - w‖)) := by
          simp only [Kg]; ring
      _ ≤ (1 / 4 : ℝ) * (Real.sqrt |t - s| + ‖x - z‖ + ε * ‖f ((t, x), y) - f ((s, z), w)‖) := by
          gcongr
      _ ≤ (1 / 2 : ℝ) * (Real.sqrt |t - s| +
            ‖appendVec (x - z) (ε • f ((t, x), y) - ε • f ((s, z), w))‖) := by
          linarith [Real.sqrt_nonneg |t - s|]
      _ ≤ parabolicNorm (t - s, appendVec (x - z) (ε • f ((t, x), y) - ε • f ((s, z), w))) :=
          hcomp1
  obtain ⟨_, hg_open, g_inv, hg_maps, hg_left, hg_right, hg_inv_upper, _⟩ :=
    parabolic_biLipschitz_bijection_open_image hU hMg hKg hupper_g hlower_g
  let embedZero : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin (m + n)) :=
    fun p ↦ e (p, 0)
  have hembed_cont : Continuous embedZero :=
    e.continuous.comp (continuous_id.prodMk continuous_const)
  have ha_mem : embedZero a ∈ g '' U := by
    refine ⟨e (a, b), ⟨(a, b), ⟨ha, hb⟩, rfl⟩, ?_⟩
    simp [g, g0, embedZero, hfab]
  let V_m : Set (ℝ × EuclideanSpace ℝ (Fin m)) := U_m ∩ embedZero ⁻¹' (g '' U)
  have hV_m_open : IsOpen V_m := hU_m.inter (hembed_cont.isOpen_preimage _ hg_open)
  have ha_V_m : a ∈ V_m := ⟨ha, ha_mem⟩
  let φ : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (e.symm (g_inv (embedZero p))).2
  have hφ_mem : ∀ p ∈ V_m, φ p ∈ U_n := by
    intro p hp
    have hginv_U : g_inv (embedZero p) ∈ U := hg_maps hp.2
    obtain ⟨q, hq, hq_eq⟩ := hginv_U
    have hsymm : e.symm (g_inv (embedZero p)) = q := by rw [← hq_eq, e.symm_apply_apply]
    simpa [φ, hsymm] using hq.2
  have hφ_zero : ∀ p ∈ V_m, f (p, φ p) = 0 := by
    intro p hp
    let q := e.symm (g_inv (embedZero p))
    have heq_apply : e q = g_inv (embedZero p) := e.apply_symm_apply _
    have hgq : g (e q) = embedZero p := by
      rw [heq_apply]
      exact hg_right hp.2
    have hq_eq : g0 q = (p, 0) := by
      have : e (g0 q) = e (p, 0) := by
        simpa [g, embedZero] using hgq
      exact e.injective this
    have hq1 : q.1 = p := congrArg Prod.fst hq_eq
    have hq2 : ε • f q = 0 := congrArg Prod.snd hq_eq
    have hfq : f q = 0 := (smul_eq_zero.mp hq2).resolve_left hε.ne'
    have hq_pair : (p, φ p) = q := Prod.ext hq1.symm rfl
    rw [hq_pair, hfq]
  have hgraph :
      {(p, y) : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n) |
        p ∈ V_m ∧ y ∈ U_n ∧ f (p, y) = 0} = {(p, φ p) | p ∈ V_m} := by
    ext ⟨p, y⟩
    simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, hy, hfy⟩
      refine ⟨p, hp, rfl, ?_⟩
      have he_U : e (p, y) ∈ U := ⟨(p, y), ⟨hp.1, hy⟩, rfl⟩
      have hge : g (e (p, y)) = embedZero p := by
        simp [g, g0, embedZero, hfy]
      have hinv_eq : g_inv (embedZero p) = e (p, y) := by
        rw [← hge]
        exact hg_left he_U
      simp [φ, hinv_eq]
    · rintro ⟨p', hp', rfl, rfl⟩
      exact ⟨hp', hφ_mem p' hp', hφ_zero p' hp'⟩
  have hφ_lip : IsLipOneHalfOn φ V_m := by
    refine ⟨2 * Kg⁻¹, by positivity, fun p hp q hq ↦ ?_⟩
    have hp_U : e (p, φ p) ∈ U := ⟨(p, φ p), ⟨hp.1, hφ_mem p hp⟩, rfl⟩
    have hq_U : e (q, φ q) ∈ U := ⟨(q, φ q), ⟨hq.1, hφ_mem q hq⟩, rfl⟩
    have hgp : g (e (p, φ p)) = embedZero p := by
      simp [g, g0, embedZero, hφ_zero p hp]
    have hgq : g (e (q, φ q)) = embedZero q := by
      simp [g, g0, embedZero, hφ_zero q hq]
    have hinv_p : g_inv (embedZero p) = e (p, φ p) := by
      rw [← hgp]
      exact hg_left hp_U
    have hinv_q : g_inv (embedZero q) = e (q, φ q) := by
      rw [← hgq]
      exact hg_left hq_U
    have hnorm_diff : parabolicNorm (e (p, φ p) - e (q, φ q)) ≤
        Kg⁻¹ * parabolicNorm (embedZero p - embedZero q) := by
      rw [← hinv_p, ← hinv_q]
      exact hg_inv_upper _ hp.2 _ hq.2
    have he_diff1 : e (p, φ p) - e (q, φ q) = (p.1 - q.1, appendVec (p.2 - q.2) (φ p - φ q)) :=
      he_sub (p, φ p) (q, φ q)
    have he_diff2 : embedZero p - embedZero q = (p.1 - q.1, appendVec (p.2 - q.2) 0) := by
      simpa [embedZero] using he_sub (p, 0) (q, 0)
    have hcomp1 := (parabolicNorm_comparability (p.1 - q.1, appendVec (p.2 - q.2) (φ p - φ q))).1
    have hcomp2 := (parabolicNorm_comparability
      (p.1 - q.1, appendVec (p.2 - q.2) (0 : EuclideanSpace ℝ (Fin n)))).2
    have happ_zero : ‖appendVec (p.2 - q.2) (0 : EuclideanSpace ℝ (Fin n))‖ ≤ ‖p.2 - q.2‖ := by
      simpa using norm_appendVec_le (p.2 - q.2) (0 : EuclideanSpace ℝ (Fin n))
    have hle_y : ‖φ p - φ q‖ ≤ Real.sqrt |p.1 - q.1| + ‖appendVec (p.2 - q.2) (φ p - φ q)‖ := by
      linarith [Real.sqrt_nonneg |p.1 - q.1|, le_norm_appendVec_right (p.2 - q.2) (φ p - φ q)]
    have hbound : parabolicNorm (embedZero p - embedZero q) ≤
        Real.sqrt |p.1 - q.1| + ‖p.2 - q.2‖ := by
      rw [he_diff2]
      linarith
    have hKg_inv_nonneg : 0 ≤ Kg⁻¹ := inv_nonneg.mpr hKg.le
    calc ‖φ p - φ q‖
        ≤ Real.sqrt |p.1 - q.1| + ‖appendVec (p.2 - q.2) (φ p - φ q)‖ := hle_y
      _ ≤ 2 * parabolicNorm (e (p, φ p) - e (q, φ q)) := by rw [he_diff1]; linarith
      _ ≤ 2 * (Kg⁻¹ * parabolicNorm (embedZero p - embedZero q)) := by gcongr
      _ ≤ 2 * (Kg⁻¹ * (Real.sqrt |p.1 - q.1| + ‖p.2 - q.2‖)) := by gcongr
      _ = (2 * Kg⁻¹) * (Real.sqrt |p.1 - q.1| + ‖p.2 - q.2‖) := by ring
  refine ⟨V_m, φ, hV_m_open, ha_V_m, Set.inter_subset_left, hφ_mem, hφ_lip, hgraph, ?_⟩
  intro φ' hφ' p hp
  have hmem : (p, φ' p) ∈
      {(p, y) : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n) |
        p ∈ V_m ∧ y ∈ U_n ∧ f (p, y) = 0} :=
    ⟨hp, (hφ' p hp).1, (hφ' p hp).2⟩
  rw [hgraph] at hmem
  obtain ⟨p', -, hp'_eq⟩ := hmem
  obtain ⟨rfl, hval⟩ := Prod.mk.inj hp'_eq
  exact hval.symm

private lemma sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sqrt b - Real.sqrt a ≤ Real.sqrt (b - a) := by
  have hle : Real.sqrt b ≤ Real.sqrt a + Real.sqrt (b - a) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt a + Real.sqrt (b - a))]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt (sub_nonneg.2 hab)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg (b - a))]
  linarith

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    abs (Real.sqrt a - Real.sqrt b) ≤ Real.sqrt |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.2 (Real.sqrt_le_sqrt hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
    exact sqrt_sub_sqrt_le ha hab
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt hba)), abs_of_nonneg (sub_nonneg.2 hba)]
    exact sqrt_sub_sqrt_le hb hba

/-- Concrete non-`$C^1$` $\mathrm{Lip}(1, 1/2)$ witness instantiating
`parabolic_implicitFunctionTheorem` at `((0, 0), 0)` on `(ℝ × ℝ¹) × ℝ¹` for
`f ((t, x), y) = y - (|t|^{1/2} + |x₀|)`. -/
theorem parabolic_implicitFunctionTheorem_witness :
    let f : (ℝ × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) :=
      fun q ↦ q.2 - WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sqrt |q.1.1| + |q.1.2.ofLp 0|)
    ∃ (V_m : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
      (φ : ℝ × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsOpen V_m ∧ ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) ∈ V_m ∧ V_m ⊆ Set.univ ∧
      (∀ p ∈ V_m, φ p ∈ Set.univ) ∧
      IsLipOneHalfOn φ V_m ∧
      {(p, y) : (ℝ × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) |
        p ∈ V_m ∧ y ∈ Set.univ ∧ f (p, y) = 0} = {(p, φ p) | p ∈ V_m} ∧
      (∀ φ' : ℝ × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        (∀ p ∈ V_m, φ' p ∈ Set.univ ∧ f (p, φ' p) = 0) → ∀ p ∈ V_m, φ' p = φ p) := by
  let g : ℝ × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sqrt |p.1| + |p.2.ofLp 0|)
  let f : (ℝ × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) :=
    fun q ↦ q.2 - g q.1
  have hg_lip : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ) (z : EuclideanSpace ℝ (Fin 1)),
      ‖g (t, x) - g (s, z)‖ ≤ ‖x - z‖ + Real.sqrt |t - s| := by
    intro t x s z
    have hsub : g (t, x) - g (s, z) = WithLp.toLp 2
        (fun _ : Fin 1 ↦ (Real.sqrt |t| - Real.sqrt |s|) + (|x.ofLp 0| - |z.ofLp 0|)) := by
      ext i
      simp [g, PiLp.sub_apply]
      ring
    have hnorm :
        ‖WithLp.toLp 2
          (fun _ : Fin 1 ↦ (Real.sqrt |t| - Real.sqrt |s|) + (|x.ofLp 0| - |z.ofLp 0|))‖ =
        |(Real.sqrt |t| - Real.sqrt |s|) + (|x.ofLp 0| - |z.ofLp 0|)| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have ht_le : abs (Real.sqrt |t| - Real.sqrt |s|) ≤ Real.sqrt |t - s| :=
      (abs_sqrt_sub_sqrt_le (abs_nonneg t) (abs_nonneg s)).trans
        (Real.sqrt_le_sqrt (abs_abs_sub_abs_le_abs_sub t s))
    have hx_le : abs (|x.ofLp 0| - |z.ofLp 0|) ≤ ‖x - z‖ :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans <| by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) 0
    rw [hsub, hnorm]
    exact (abs_add_le _ _).trans (by linarith)
  refine parabolic_implicitFunctionTheorem
    (a := ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))))
    (b := (0 : EuclideanSpace ℝ (Fin 1)))
    (f := f)
    isOpen_univ isOpen_univ (Set.mem_univ _) (Set.mem_univ _)
    (by ext i; simp [f, g]) zero_lt_one zero_lt_one ?_ ?_
  · intro t x y s z w _ _ _ _
    have hsub : f ((t, x), y) - f ((s, z), w) = (y - w) - (g (t, x) - g (s, z)) := by
      simp only [f]
      abel
    rw [hsub, one_mul]
    exact (norm_sub_le _ _).trans (by linarith [hg_lip t x s z])
  · intro t x y w _ _ _
    rw [show f ((t, x), y) - f ((t, x), w) = y - w from by simp only [f]; abel, one_mul]

/-- The implicit function `φ` solving `f ((t, x), φ (t, x)) = 0` for the witness
`f ((t, x), y) = y - (|t|^{1/2} + |x₀|)` is not Lipschitz in the time variable `t` on any open
neighborhood `V_m` of `(0, 0)` (and hence is not $C^1$). -/
theorem parabolic_implicitFunctionTheorem_witness_not_lipschitz_in_time
    {V_m : Set (ℝ × EuclideanSpace ℝ (Fin 1))}
    (hV_m : IsOpen V_m) (h0 : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) ∈ V_m)
    {φ : ℝ × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hgraph : ∀ p ∈ V_m,
      φ p - WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sqrt |p.1| + |p.2.ofLp 0|) = 0) :
    ¬ ∃ L : ℝ, ∀ t : ℝ, (t, (0 : EuclideanSpace ℝ (Fin 1))) ∈ V_m →
      ‖φ (t, 0) - φ (0, 0)‖ ≤ L * |t| := by
  rintro ⟨L, hL⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 hV_m (0, 0) h0
  set K : ℝ := max L 1 + 1
  have hK_pos : 0 < K := by positivity
  set t : ℝ := min (r / 2) (1 / K ^ 2)
  have ht_pos : 0 < t := lt_min (half_pos hr_pos) (one_div_pos.2 (sq_pos_of_pos hK_pos))
  have ht_mem : (t, (0 : EuclideanSpace ℝ (Fin 1))) ∈ V_m := by
    apply hr_ball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_self, abs_of_pos ht_pos,
      max_eq_left ht_pos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hφt : φ (t, 0) = WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sqrt t) := by
    ext i
    simp [sub_eq_zero.1 (hgraph _ ht_mem), abs_of_pos ht_pos]
  have hφ0 : φ (0, 0) = 0 := by
    ext i
    simp [sub_eq_zero.1 (hgraph _ h0)]
  have hnorm_φ : ‖φ (t, 0) - φ (0, 0)‖ = Real.sqrt t := by
    rw [hφt, hφ0, sub_zero, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
  have hsqrt_le : Real.sqrt t ≤ 1 / K := by
    calc Real.sqrt t ≤ Real.sqrt (1 / K ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = 1 / K := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hK_pos.le]
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht_pos
  have hbound : Real.sqrt t ≤ max L 1 * (Real.sqrt t * Real.sqrt t) := by
    rw [Real.mul_self_sqrt ht_pos.le]
    calc Real.sqrt t = ‖φ (t, 0) - φ (0, 0)‖ := hnorm_φ.symm
      _ ≤ L * |t| := hL t ht_mem
      _ = L * t := by rw [abs_of_pos ht_pos]
      _ ≤ max L 1 * t := mul_le_mul_of_nonneg_right (le_max_left L 1) ht_pos.le
  have hstep : Real.sqrt t ≤ (max L 1 / K) * Real.sqrt t := by
    calc Real.sqrt t ≤ (max L 1 * Real.sqrt t) * Real.sqrt t := by linarith
      _ ≤ (max L 1 * (1 / K)) * Real.sqrt t := by gcongr
      _ = (max L 1 / K) * Real.sqrt t := by ring
  have hK_le : K ≤ max L 1 := (one_le_div hK_pos).1 (by nlinarith)
  linarith

end Papers.arxiv_2601_12609
