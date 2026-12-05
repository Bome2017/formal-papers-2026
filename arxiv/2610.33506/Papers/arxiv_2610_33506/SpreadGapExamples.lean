module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandeep Kumar, Brij Kishore Tyagi, "On some
   bounds for cardinal invariants of the space of quasicontinuous functions with the topology of
   pointwise convergence", arXiv:2610.33506, https://arxiv.org/abs/2610.33506. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33506.DiscreteSumExamples

/-!
# Arbitrary Density-Tightness vs. Lindelöf Gap and Finite-Power Spread Counterexamples

Formalization of Example 4.10 and Example 4.16 from Section 4 of Mandeep Kumar and Brij Kishore
Tyagi, *On
some bounds for cardinal invariants of the space of quasicontinuous functions with the topology of
pointwise convergence* (`arXiv:2610.33506`).

## Main declarations

- `Papers.arxiv_2610_33506.metrizableSpace_convergentReciprocalSet`,
  `Papers.arxiv_2610_33506.regularSpace_convergentReciprocalSet`,
  `Papers.arxiv_2610_33506.t1Space_convergentReciprocalSet`,
  `Papers.arxiv_2610_33506.firstCountableTopology_convergentReciprocalSet`,
  `Papers.arxiv_2610_33506.densityTight_fin_convergentReciprocalSet`,
  `Papers.arxiv_2610_33506.oneConvergentReciprocal`,
  `Papers.arxiv_2610_33506.isOpen_singleton_oneConvergentReciprocal`,
  `Papers.arxiv_2610_33506.continuous_eval_oneConvergentReciprocal`,
  `Papers.arxiv_2610_33506.surjective_eval_oneConvergentReciprocal`,
  `Papers.arxiv_2610_33506.densityTight_fin_convergentReciprocalSet_lt_lindelofNum_qp`,
  `Papers.arxiv_2610_33506.densityTight_fin_convergentReciprocalSet_lt_lindelofNum_qp_zero`,
  `Papers.arxiv_2610_33506.lt_card_withTopology_set_ord`,
  `Papers.arxiv_2610_33506.densityTight_fin_convergentReciprocalSet_lt_lindelofNum_qp_powerset`,

  `densityTight_fin_convergentReciprocalSet_lt_lindelofNum_qp_powerset_zero`:
  Example 4.10, showing $dt(S^n) = \aleph_0 \le \kappa <
  l(Q_p(S, Y))$ for any infinite cardinal $\kappa$ and discrete $Y$ with $\#Y > \kappa$.
- `Papers.arxiv_2610_33506.finPowerIndicatorFamily`,
  `Papers.arxiv_2610_33506.discreteTopology_finPowerIndicatorFamily`,
  `Papers.arxiv_2610_33506.mk_finPowerIndicatorFamily`,
  `Papers.arxiv_2610_33506.spreadCard_fin_real`,

  `spreadCard_fin_real_lt_spreadCard_fin_pointwiseQuasicontinuousMap_real`,
  `Papers.arxiv_2610_33506.spreadCard_fin_pointwiseQuasicontinuousMap_real`:
  Example 4.16, proving
  $s(\mathbb{R}^n) = \aleph_0 < \mathfrak{c} = s((Q_p(\mathbb{R}, \mathbb{R}))^n)$ for every
  $n \ge 1$.

## Source correspondence

- `On_some_bounds_for_cardinal_invariants.tex`:
  - Example 4.10 (, lines 441–443).
  - Example 4.16 (, lines 506–509).

## Formalization Notes

None.
-/

public section

open Cardinal Filter Function PaperLib.TopologicalSpace Set TopologicalSpace Topology
open scoped Topology

universe u

namespace Papers.arxiv_2610_33506

/-! ### 1. Example 4.10: Arbitrary gap between $dt(S^n)$ and $l(Q_p(S, Y))$ -/

section DensityTightnessVsLindelofExamples

/-- The compact subspace $S = \{0\} \cup \{1 / m : m \in \mathbb{N}^+\} \subseteq \mathbb{R}$
is metrizable. -/
theorem metrizableSpace_convergentReciprocalSet :
    TopologicalSpace.MetrizableSpace ↥convergentReciprocalSet :=
  inferInstance

/-- The compact metrizable subspace $S$ is regular. -/
theorem regularSpace_convergentReciprocalSet : RegularSpace ↥convergentReciprocalSet :=
  inferInstance

/-- The compact metrizable subspace $S$ is $T_1$. -/
theorem t1Space_convergentReciprocalSet : T1Space ↥convergentReciprocalSet :=
  inferInstance

/-- The compact metrizable subspace $S$ is first countable. -/
theorem firstCountableTopology_convergentReciprocalSet :
    FirstCountableTopology ↥convergentReciprocalSet :=
  inferInstance

/-- Every finite power $S^n$ ($n \in \mathbb{N}$) has countable density tightness
$dt(S^n) = \aleph_0$. -/
theorem densityTight_fin_convergentReciprocalSet (n : ℕ) :
    densityTight (Fin n → ↥convergentReciprocalSet) = Cardinal.aleph0 := by
  refine le_antisymm ?_ (aleph0_le_densityTight _)
  rw [densityTight_eq_max]
  exact max_le le_rfl (densityTightness_le_aleph0_of_firstCountableTopology _)

/-- The isolated point $1 \in S = \{0\} \cup \{1 / m : m \in \mathbb{N}^+\}$. -/
@[expose] def oneConvergentReciprocal : ↥convergentReciprocalSet :=
  ⟨1, Or.inr ⟨0, by norm_num⟩⟩

theorem oneConvergentReciprocal_def :
    oneConvergentReciprocal = ⟨1, Or.inr ⟨0, by norm_num⟩⟩ := rfl

@[simp] theorem coe_oneConvergentReciprocal : (oneConvergentReciprocal : ℝ) = 1 := rfl

/-- The point $1 \in S$ is isolated in $S$. -/
theorem isOpen_singleton_oneConvergentReciprocal :
    IsOpen ({oneConvergentReciprocal} : Set ↥convergentReciprocalSet) := by
  have heq : ({oneConvergentReciprocal} : Set ↥convergentReciprocalSet) =
      Subtype.val ⁻¹' Set.Ioo (3 / 4 : ℝ) (3 / 2) := by
    ext ⟨x, hx⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_Ioo, Subtype.ext_iff,
      coe_oneConvergentReciprocal]
    constructor
    · rintro rfl
      norm_num
    · rintro ⟨hx1, _⟩
      rcases mem_convergentReciprocalSet_iff.mp hx with rfl | ⟨m, rfl⟩
      · norm_num at hx1
      · rcases m with _ | m
        · norm_num
        · have hm2 : (2 : ℝ) ≤ (m : ℝ) + 1 + 1 := by
            linarith [Nat.cast_nonneg (α := ℝ) m]
          have hle : (1 : ℝ) / ((↑(m + 1) : ℝ) + 1) ≤ 1 / 2 := by
            push_cast
            exact one_div_le_one_div_of_le (by norm_num) hm2
          linarith
  rw [heq]
  exact isOpen_Ioo.preimage continuous_subtype_val

/-- Evaluation at $1 \in S$ is continuous on $Q_p(S, Y)$. -/
theorem continuous_eval_oneConvergentReciprocal (Y : Type u) [TopologicalSpace Y] :
    Continuous (fun f : PointwiseQuasicontinuousMap ↥convergentReciprocalSet Y ↦
      f oneConvergentReciprocal) :=
  PointwiseQuasicontinuousMap.continuous_eval_const oneConvergentReciprocal

/-- Evaluation at $1 \in S$ is surjective onto $Y$. -/
theorem surjective_eval_oneConvergentReciprocal (Y : Type u) [TopologicalSpace Y] :
    Function.Surjective (fun f : PointwiseQuasicontinuousMap ↥convergentReciprocalSet Y ↦
      f oneConvergentReciprocal) :=
  fun y ↦ ⟨PointwiseQuasicontinuousMap.const ↥convergentReciprocalSet y, rfl⟩

/-- For any infinite cardinal $\kappa$ and
discrete space $Y$ with $\#Y > \kappa$, $\mathrm{lift}\,dt(S^n) \le \kappa < l(Q_p(S, Y))$ for
every $n \in \mathbb{N}$. -/
theorem densityTight_fin_convergentReciprocalSet_lt_lindelofNum_qp
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (Y : Type u) [TopologicalSpace Y] [DiscreteTopology Y] (hY : κ < #Y) :
    (∀ n : ℕ, Cardinal.lift.{u} (densityTight (Fin n → ↥convergentReciprocalSet)) ≤ κ) ∧
      κ < lindelofNum (PointwiseQuasicontinuousMap ↥convergentReciprocalSet Y) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [densityTight_fin_convergentReciprocalSet n]
    simpa using hκ
  · have hSurj := lindelofDegree_le_of_continuous_surjective
      (continuous_eval_oneConvergentReciprocal Y) (surjective_eval_oneConvergentReciprocal Y)
    rw [Cardinal.lift_le, lindelofDegree_eq_card_of_discreteTopology Y] at hSurj
    refine hY.trans_le (hSurj.trans ?_)
    rw [lindelofNum_eq_max]
    exact le_max_right _ _

/-- Universe-`0` specialization: for any infinite cardinal $\kappa : \mathrm{Cardinal}.\{0\}$ and
discrete space $Y : \mathrm{Type}$ with $\#Y > \kappa$, $dt(S^n) \le \kappa < l(Q_p(S, Y))$ for
every $n \in \mathbb{N}$. -/
theorem densityTight_fin_convergentReciprocalSet_lt_lindelofNum_qp_zero
    {κ : Cardinal.{0}} (hκ : Cardinal.aleph0 ≤ κ)
    (Y : Type) [TopologicalSpace Y] [DiscreteTopology Y] (hY : κ < #Y) :
    (∀ n : ℕ, densityTight (Fin n → ↥convergentReciprocalSet) ≤ κ) ∧
      κ < lindelofNum (PointwiseQuasicontinuousMap ↥convergentReciprocalSet Y) := by
  simpa using densityTight_fin_convergentReciprocalSet_lt_lindelofNum_qp hκ Y hY

/-- By Cantor's theorem, $\kappa < \#\mathcal{P}(\kappa)$ for the discrete power-set space
$\mathcal{P}(\kappa.\mathrm{ord}.\mathrm{ToType})$. -/
theorem lt_card_withTopology_set_ord (κ : Cardinal.{u}) :
    κ < #(WithTopology (Set κ.ord.ToType) ⊥) := by
  have hcard : #(WithTopology (Set κ.ord.ToType) ⊥) = #(Set κ.ord.ToType) :=
    Cardinal.mk_congr
      { toFun := WithTopology.ofTopology (t := (⊥ : TopologicalSpace (Set κ.ord.ToType))),
        invFun := WithTopology.toTopology ⊥,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hcard, Cardinal.mk_set, Cardinal.mk_ord_toType]
  exact Cardinal.cantor κ

/-- Concrete instantiation on the discrete space $\mathcal{P}(\kappa.\mathrm{ord}.\mathrm{ToType})$:
for every infinite $\kappa$,
$\mathrm{lift}\,dt(S^n) \le \kappa < l(Q_p(S, \mathcal{P}(\kappa)_{\mathrm{disc}}))$. -/
theorem densityTight_fin_convergentReciprocalSet_lt_lindelofNum_qp_powerset
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) :
    (∀ n : ℕ, Cardinal.lift.{u} (densityTight (Fin n → ↥convergentReciprocalSet)) ≤ κ) ∧
      κ < lindelofNum (PointwiseQuasicontinuousMap ↥convergentReciprocalSet
        (WithTopology (Set κ.ord.ToType) ⊥)) := by
  have hdisc : DiscreteTopology (WithTopology (Set κ.ord.ToType) ⊥) :=
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ trivial
  exact densityTight_fin_convergentReciprocalSet_lt_lindelofNum_qp hκ
    (WithTopology (Set κ.ord.ToType) ⊥) (lt_card_withTopology_set_ord κ)

/-- Universe-`0` concrete instantiation on discrete
$\mathcal{P}(\kappa.\mathrm{ord}.\mathrm{ToType})$:
$dt(S^n) \le \kappa < l(Q_p(S, \mathcal{P}(\kappa)_{\mathrm{disc}}))$. -/
theorem densityTight_fin_convergentReciprocalSet_lt_lindelofNum_qp_powerset_zero
    {κ : Cardinal.{0}} (hκ : Cardinal.aleph0 ≤ κ) :
    (∀ n : ℕ, densityTight (Fin n → ↥convergentReciprocalSet) ≤ κ) ∧
      κ < lindelofNum (PointwiseQuasicontinuousMap ↥convergentReciprocalSet
        (WithTopology (Set κ.ord.ToType) ⊥)) := by
  simpa using densityTight_fin_convergentReciprocalSet_lt_lindelofNum_qp_powerset hκ

end DensityTightnessVsLindelofExamples

/-! ### 2. Example 4.16: Finite-power spread counterexamples -/

section FinitePowerSpreadExamples

/-- For $n > 0$, the discrete family
$D_n = \{(f_a, \mathbf{0}, \dots, \mathbf{0}) : a \in \mathbb{R}\} \subseteq
(Q_p(\mathbb{R}, \mathbb{R}))^n$,
where $f_a = \mathrm{intervalIndicatorQp}\,0\,1\,a$. -/
@[expose] noncomputable def finPowerIndicatorFamily (n : ℕ) (hn : 0 < n) :
    Set (Fin n → PointwiseQuasicontinuousMap ℝ ℝ) :=
  Set.range (fun a : ℝ ↦
    Function.update (fun _ : Fin n ↦ PointwiseQuasicontinuousMap.const ℝ (0 : ℝ))
      ⟨0, hn⟩ (intervalIndicatorQp (0 : ℝ) 1 a))

theorem finPowerIndicatorFamily_def (n : ℕ) (hn : 0 < n) :
    finPowerIndicatorFamily n hn =
      Set.range (fun a : ℝ ↦
        Function.update (fun _ : Fin n ↦ PointwiseQuasicontinuousMap.const ℝ (0 : ℝ))
          ⟨0, hn⟩ (intervalIndicatorQp (0 : ℝ) 1 a)) := rfl

@[simp, grind =] theorem mem_finPowerIndicatorFamily_iff (n : ℕ) (hn : 0 < n)
    {g : Fin n → PointwiseQuasicontinuousMap ℝ ℝ} :
    g ∈ finPowerIndicatorFamily n hn ↔
      ∃ a : ℝ, Function.update (fun _ : Fin n ↦ PointwiseQuasicontinuousMap.const ℝ (0 : ℝ))
        ⟨0, hn⟩ (intervalIndicatorQp (0 : ℝ) 1 a) = g := Iff.rfl

/-- For every $n > 0$, $D_n$ is a discrete subspace of $(Q_p(\mathbb{R}, \mathbb{R}))^n$. -/
theorem discreteTopology_finPowerIndicatorFamily (n : ℕ) (hn : 0 < n) :
    DiscreteTopology ↥(finPowerIndicatorFamily n hn) := by
  rw [discreteTopology_subtype_iff_exists_isOpen]
  rintro ⟨g, hg⟩
  obtain ⟨a, rfl⟩ := (mem_finPowerIndicatorFamily_iff n hn).mp hg
  obtain ⟨N, hNo, haN, hisol⟩ := isolated_intervalIndicatorQp (y₀ := (0 : ℝ)) (y₁ := 1)
    zero_ne_one a
  let W : Set (Fin n → PointwiseQuasicontinuousMap ℝ ℝ) :=
    (fun h : Fin n → PointwiseQuasicontinuousMap ℝ ℝ ↦ h ⟨0, hn⟩) ⁻¹' N
  refine ⟨W, hNo.preimage (continuous_apply (⟨0, hn⟩ : Fin n)), ?_, ?_⟩
  · simpa [W, Function.update_self] using haN
  · rintro h ⟨hhW, hhmem⟩
    obtain ⟨b, rfl⟩ := (mem_finPowerIndicatorFamily_iff n hn).mp hhmem
    have hgb : intervalIndicatorQp (0 : ℝ) 1 b ∈ N := by
      simpa [W, Function.update_self] using hhW
    rw [hisol b hgb]
    exact Set.mem_singleton _

/-- For every $n > 0$, the discrete family $D_n$ has cardinality $\mathfrak{c}$. -/
theorem mk_finPowerIndicatorFamily (n : ℕ) (hn : 0 < n) :
    #(finPowerIndicatorFamily n hn) = Cardinal.continuum := by
  let φ : ℝ → Fin n → PointwiseQuasicontinuousMap ℝ ℝ := fun a ↦
    Function.update (fun _ : Fin n ↦ PointwiseQuasicontinuousMap.const ℝ (0 : ℝ))
      ⟨0, hn⟩ (intervalIndicatorQp (0 : ℝ) 1 a)
  have hinj : Function.Injective φ := fun a b hab ↦ by
    have h0 := congrFun hab ⟨0, hn⟩
    simp only [φ, Function.update_self] at h0
    exact intervalIndicatorQp_injective zero_ne_one h0
  rw [finPowerIndicatorFamily_def, Cardinal.mk_range_eq _ hinj, Cardinal.mk_real]

/-- For every $n \in \mathbb{N}$, the Euclidean power $\mathbb{R}^n$ has countable spread
$s(\mathbb{R}^n) = \aleph_0$. -/
theorem spreadCard_fin_real (n : ℕ) : spreadCard (Fin n → ℝ) = Cardinal.aleph0 := by
  refine le_antisymm ?_ (aleph0_le_spreadCard _)
  refine (spreadCard_le_hereditaryDensityCard.trans hereditaryDensityCard_le_weightCard).trans ?_
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis (Fin n → ℝ)
  have : Countable ↥B := hBcnt.to_subtype
  rw [weightCard_eq_max]
  exact max_le le_rfl ((topologicalWeight_le_card_of_isTopologicalBasis hBbasis).trans
    Cardinal.mk_le_aleph0)

/-- For every $n > 0$,
$s(\mathbb{R}^n) = \aleph_0 < \mathfrak{c} \le s((Q_p(\mathbb{R}, \mathbb{R}))^n)$. -/
theorem spreadCard_fin_real_lt_spreadCard_fin_pointwiseQuasicontinuousMap_real
    (n : ℕ) (hn : 0 < n) :
    spreadCard (Fin n → ℝ) < spreadCard (Fin n → PointwiseQuasicontinuousMap ℝ ℝ) := by
  rw [spreadCard_fin_real n]
  refine Cardinal.aleph0_lt_continuum.trans_le ?_
  rw [← mk_finPowerIndicatorFamily n hn, spreadCard_eq_max]
  exact (card_le_topologicalSpread_of_discreteTopology
    (discreteTopology_finPowerIndicatorFamily n hn)).trans (le_max_right _ _)

private lemma topologicalWeight_fin_le_max_aleph0 {Z : Type u} [TopologicalSpace Z] (n : ℕ) :
    topologicalWeight (Fin n → Z) ≤ max Cardinal.aleph0 (topologicalWeight Z) := by
  obtain ⟨B, hBbasis, hBcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight Z
  let box : (Fin n → ↥B) → Set (Fin n → Z) := fun b ↦ Set.pi Set.univ fun i ↦ (b i).1
  have hbasis : IsTopologicalBasis (Set.range box) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨b, rfl⟩
      exact isOpen_set_pi Set.finite_univ fun i _ ↦ hBbasis.isOpen (b i).2
    · intro x W hxW hWo
      obtain ⟨I, U, hU, hsub⟩ := isOpen_pi_iff.mp hWo x hxW
      have hex : ∀ i : Fin n, ∃ b : ↥B, x i ∈ b.1 ∧ (i ∈ I → b.1 ⊆ U i) := fun i ↦ by
        by_cases hi : i ∈ I
        · obtain ⟨b, hbB, hxb, hbU⟩ :=
            hBbasis.exists_subset_of_mem_open (hU i hi).2 (hU i hi).1
          exact ⟨⟨b, hbB⟩, hxb, fun _ ↦ hbU⟩
        · obtain ⟨b, hbB, hxb, _⟩ :=
            hBbasis.exists_subset_of_mem_open (Set.mem_univ (x i)) isOpen_univ
          exact ⟨⟨b, hbB⟩, hxb, fun h ↦ absurd h hi⟩
      choose b hxb hbU using hex
      refine ⟨box b, ⟨b, rfl⟩, fun i _ ↦ hxb i, ?_⟩
      intro y hy
      exact hsub fun i hi ↦ hbU i hi (hy i (Set.mem_univ i))
  let μ : Cardinal.{u} := max Cardinal.aleph0 (topologicalWeight Z)
  have hμ_inf : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hpow : ∀ k : ℕ, μ ^ k ≤ μ := by
    intro k
    induction k with
    | zero => simp [Cardinal.one_le_aleph0.trans hμ_inf]
    | succ k ih =>
      rw [pow_succ]
      exact (mul_le_mul' ih le_rfl).trans_eq (Cardinal.mul_eq_self hμ_inf)
  have hcardB : #↥B ≤ μ := hBcard ▸ le_max_right _ _
  have hle : #(Fin n → ↥B) ≤ μ := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id', Cardinal.mk_fintype (Fin n), Fintype.card_fin,
      Cardinal.lift_natCast, Cardinal.power_natCast]
    exact (pow_le_pow_left' hcardB n).trans (hpow n)
  exact ((topologicalWeight_le_card_of_isTopologicalBasis hbasis).trans
    Cardinal.mk_range_le).trans hle

/-- Exact evaluation $s((Q_p(\mathbb{R}, \mathbb{R}))^n) = \mathfrak{c}$ for every $n > 0$. -/
theorem spreadCard_fin_pointwiseQuasicontinuousMap_real (n : ℕ) (hn : 0 < n) :
    spreadCard (Fin n → PointwiseQuasicontinuousMap ℝ ℝ) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have hw : weightCard (PointwiseQuasicontinuousMap ℝ ℝ) = Cardinal.continuum :=
      weightCard_pointwiseQuasicontinuousMap_real
    rw [weightCard_eq_max] at hw
    have hw0 : topologicalWeight (PointwiseQuasicontinuousMap ℝ ℝ) ≤ Cardinal.continuum :=
      (le_max_right _ _).trans_eq hw
    have hfinw : topologicalWeight (Fin n → PointwiseQuasicontinuousMap ℝ ℝ) ≤
        Cardinal.continuum :=
      (topologicalWeight_fin_le_max_aleph0 n).trans
        (max_le Cardinal.aleph0_le_continuum hw0)
    have hfinwCard : weightCard (Fin n → PointwiseQuasicontinuousMap ℝ ℝ) ≤ Cardinal.continuum := by
      rw [weightCard_eq_max]
      exact max_le Cardinal.aleph0_le_continuum hfinw
    exact (spreadCard_le_hereditaryDensityCard.trans
      hereditaryDensityCard_le_weightCard).trans hfinwCard
  · rw [← mk_finPowerIndicatorFamily n hn, spreadCard_eq_max]
    exact (card_le_topologicalSpread_of_discreteTopology
      (discreteTopology_finPowerIndicatorFamily n hn)).trans (le_max_right _ _)

end FinitePowerSpreadExamples

end Papers.arxiv_2610_33506
