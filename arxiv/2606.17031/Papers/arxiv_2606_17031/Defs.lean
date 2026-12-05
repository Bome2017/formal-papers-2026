module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhod Haydarov, Shirali Kadyrov,
   Mirmukhsin Makhmudov, Khudoyor Mamayusupov, "Effective Intrinsic Ergodicity for renewal-type
   potentials on S-gap shifts", arXiv:2606.17031, https://arxiv.org/abs/2606.17031v1, DOI:
   https://doi.org/10.1007/s00605-026-02255-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential
public import PaperLib.Dynamics.SymbolicDynamics.Entropy
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.Dynamics.ThermodynamicFormalism.Pressure
public import PaperLib.Dynamics.TopologicalEntropy.Symbolic
public import Mathlib.Dynamics.TopologicalEntropy.Semiconj
public import Mathlib.Topology.MetricSpace.PiNat
public import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Core Definitions for Renewal-Type Potentials on One-Sided $S$-Gap Shifts

Foundational definitions for Farhod Haydarov, Shirali Kadyrov, Mirmukhsin Makhmudov, and
Khudoyor Mamayusupov, *Effective Intrinsic Ergodicity for renewal-type potentials on
$S$-gap shifts*:
- The one-sided $S$-gap subshift $X_S \subset \{0,1\}^{\mathbb{N}_0}$ (`sGapSubshift`, `SGapSpace`,
  `sGapShift`), the fixed sequence $0^\infty$ (`zeroSeq`), and the one-symbol cylinder $E = [1]$
  (`cylinderOne`).
- Symbolic $\theta$-metrics (`piThetaMetricSpace`, `sGapMetricSpace`, `renewalMetricSpace`)
  inducing the product/subspace uniformities and Hölder spaces $C^\theta(X_S)$, $C^\theta(Y_S)$
  (`IsSGapHolder`, `sGapHolderNorm`, `IsRenewalHolder`, `renewalHolderNorm`).
- The induced renewal shift $Y_S = S^{\mathbb{N}_0}$ (`RenewalSpace`, `renewalShift`), coding map
  $\pi : Y_S \to X_S$ (`renewalEncode`), return time $\tau(y) = y_0 + 1$ (`returnTime`), induced
  return sum $F_f$ (`returnSum`), tower lift $L(\nu)$ (`towerLift`), and free energy defect
  $\Delta_\phi(\mu)$ (`freeEnergyDefect`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Filter NNReal

namespace Papers.arxiv_2606_17031

/-! ### One-sided $S$-gap shifts -/

/-- The carrier set $X_S \subset \{0,1\}^{\mathbb{N}_0}$ of sequences in which the number of
zeros (`false`) between any two consecutive ones (`true`) belongs to $S \subseteq \mathbb{N}$. -/
@[expose] def sGapSet (S : Set ℕ) : Set (ℕ → Bool) :=
  {x | ∀ i j : ℕ, i < j → x i = true → x j = true →
    (∀ k, i < k → k < j → x k = false) → j - i - 1 ∈ S}

lemma mem_sGapSet_iff {S : Set ℕ} {x : ℕ → Bool} :
    x ∈ sGapSet S ↔ ∀ i j : ℕ, i < j → x i = true → x j = true →
      (∀ k, i < k → k < j → x k = false) → j - i - 1 ∈ S := Iff.rfl

theorem isClosed_sGapSet (S : Set ℕ) : IsClosed (sGapSet S) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_compl_iff, mem_sGapSet_iff, not_forall] at hx
  obtain ⟨i, j, hij, hxi, hxj, hmid, hgap⟩ := hx
  refine Filter.mem_of_superset (x := {y : ℕ → Bool | ∀ m ≤ j, y m = x m}) ?_ ?_
  · have hpi : {y : ℕ → Bool | ∀ m ≤ j, y m = x m} =
        (Finset.Iic j : Set ℕ).pi (fun m => {x m}) := by
      ext y; simp [Set.mem_pi]
    rw [hpi]
    exact IsOpen.mem_nhds
      (isOpen_set_pi (Finset.Iic j).finite_toSet fun _ _ => isOpen_discrete _)
      (by simp)
  · intro y hy hmem
    have hyi : y i = true := by rw [hy i (le_of_lt hij), hxi]
    have hyj : y j = true := by rw [hy j le_rfl, hxj]
    have hymid : ∀ k, i < k → k < j → y k = false := fun k hki hkj => by
      rw [hy k (le_of_lt hkj), hmid k hki hkj]
    exact hgap (hmem i j hij hyi hyj hymid)

theorem mapsTo_shift_sGapSet (S : Set ℕ) :
    MapsTo (SymbolicDynamics.FullShift.shift (1 : ℕ)) (sGapSet S) (sGapSet S) := by
  intro x hx i j hij hxi hxj hmid
  simp only [SymbolicDynamics.FullShift.shift_apply, add_comm 1] at hxi hxj hmid
  have hmem := hx (i + 1) (j + 1) (Nat.add_lt_add_right hij 1) hxi hxj fun k hki hkj => by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    rw [hk1]
    exact hmid (k - 1) (by omega) (by omega)
  have hsub : j + 1 - (i + 1) - 1 = j - i - 1 := by omega
  rwa [hsub] at hmem

/-- The one-sided $S$-gap subshift inside the binary full shift `ℕ → Bool`. -/
@[expose] def sGapSubshift (S : Set ℕ) : SymbolicDynamics.FullShift.Subshift Bool ℕ where
  carrier := sGapSet S
  isClosed := isClosed_sGapSet S
  mapsTo := SymbolicDynamics.FullShift.mapsTo_shift_of_mapsTo_one (mapsTo_shift_sGapSet S)

@[simp]
lemma coe_sGapSubshift (S : Set ℕ) : (sGapSubshift S : Set (ℕ → Bool)) = sGapSet S := rfl

/-- The compact symbolic state space $X_S$ of the one-sided $S$-gap shift. -/
abbrev SGapSpace (S : Set ℕ) : Type := ↥(sGapSubshift S)

/-- The left shift $\sigma : X_S \to X_S$ on the one-sided $S$-gap shift. -/
@[expose] def sGapShift (S : Set ℕ) : SGapSpace S → SGapSpace S :=
  (sGapSubshift S).restrictShift (1 : ℕ)

@[simp]
lemma coe_sGapShift (S : Set ℕ) (x : SGapSpace S) :
    ((sGapShift S x : SGapSpace S) : ℕ → Bool) =
      SymbolicDynamics.FullShift.shift (1 : ℕ) (x : ℕ → Bool) := rfl

@[simp]
lemma sGapShift_apply (S : Set ℕ) (x : SGapSpace S) (k : ℕ) :
    (sGapShift S x : ℕ → Bool) k = (x : ℕ → Bool) (k + 1) := by
  simp [coe_sGapShift, SymbolicDynamics.FullShift.shift_apply, add_comm]

@[simp]
lemma sGapShift_iterate_apply (S : Set ℕ) (n k : ℕ) (x : SGapSpace S) :
    ((sGapShift S)^[n] x : ℕ → Bool) k = (x : ℕ → Bool) (k + n) := by
  induction n generalizing k x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simpa [sGapShift_apply, Nat.add_assoc] using ih k (sGapShift S x)

theorem continuous_sGapShift (S : Set ℕ) : Continuous (sGapShift S) :=
  (sGapSubshift S).continuous_restrictShift (1 : ℕ)

theorem measurable_sGapShift (S : Set ℕ) : Measurable (sGapShift S) :=
  (continuous_sGapShift S).measurable

theorem coverEntropy_sGapShift_lt_top (S : Set ℕ) :
    Dynamics.coverEntropy (sGapShift S) Set.univ < ⊤ := by
  have hsemiconj : Function.Semiconj (Subtype.val : SGapSpace S → ℕ → Bool)
      (sGapShift S) (Dynamics.oneSidedShift (A := Bool)) := fun x => by
    rw [Dynamics.oneSidedShift_eq_fullShift, coe_sGapShift]
  have heq : Dynamics.coverEntropy (sGapShift S) Set.univ =
      Dynamics.coverEntropy (Dynamics.oneSidedShift (A := Bool)) (sGapSet S) := by
    have h := Dynamics.coverEntropy_image_of_comap (Pi.uniformSpace _) hsemiconj Set.univ
    simpa [coe_sGapSubshift] using h.symm
  rw [heq]
  refine lt_of_le_of_lt (Dynamics.coverEntropy_oneSidedShift_le_log_card (sGapSet S)) ?_
  simp

/-- The all-zeros sequence $0^\infty = 000\cdots \in X_S$. -/
@[expose] def zeroSeq (S : Set ℕ) : SGapSpace S :=
  ⟨fun _ => false, fun _ _ _ h => by simp at h⟩

@[simp]
lemma coe_zeroSeq (S : Set ℕ) (k : ℕ) : (zeroSeq S : ℕ → Bool) k = false := rfl

@[simp]
lemma sGapShift_zeroSeq (S : Set ℕ) : sGapShift S (zeroSeq S) = zeroSeq S := by
  ext k; simp

/-- The one-symbol cylinder $E = [1] = \{x \in X_S : x_0 = 1\}$. -/
@[expose] def cylinderOne (S : Set ℕ) : Set (SGapSpace S) :=
  {x | (x : ℕ → Bool) 0 = true}

@[simp]
lemma mem_cylinderOne_iff {S : Set ℕ} {x : SGapSpace S} :
    x ∈ cylinderOne S ↔ (x : ℕ → Bool) 0 = true := Iff.rfl

theorem isClopen_cylinderOne (S : Set ℕ) : IsClopen (cylinderOne S) := by
  have heq : cylinderOne S = (fun x : SGapSpace S => (x : ℕ → Bool) 0) ⁻¹' {true} := rfl
  rw [heq]
  exact (isClopen_discrete {true}).preimage
    ((continuous_apply 0).comp continuous_subtype_val)

theorem measurableSet_cylinderOne (S : Set ℕ) : MeasurableSet (cylinderOne S) :=
  (isClopen_cylinderOne S).isClosed.measurableSet

/-! ### Symbolic $\theta$-metric and Hölder spaces -/

/-- Symbolic $\theta$-distance $d_\theta(x, y) = \theta^{t(x,y)}$ for $x \ne y$ and $0$ for
$x = y$, where $t(x, y)$ is the first coordinate at which $x$ and $y$ differ. -/
@[expose] def thetaDist {E : ℕ → Type*} (θ : ℝ) (x y : ∀ n, E n) : ℝ :=
  @ite _ (x ≠ y) (Classical.propDecidable _) (θ ^ PiNat.firstDiff x y) 0

@[simp]
lemma thetaDist_self {E : ℕ → Type*} (θ : ℝ) (x : ∀ n, E n) :
    thetaDist θ x x = 0 := by
  dsimp [thetaDist]
  rw [ite_eq_right]
  intro h; exact absurd rfl h

lemma thetaDist_eq_of_ne {E : ℕ → Type*} (θ : ℝ) {x y : ∀ n, E n} (h : x ≠ y) :
    thetaDist θ x y = θ ^ PiNat.firstDiff x y := by
  dsimp [thetaDist]
  rw [ite_eq_left]
  intro heq; exact h heq

lemma thetaDist_comm {E : ℕ → Type*} (θ : ℝ) (x y : ∀ n, E n) :
    thetaDist θ x y = thetaDist θ y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · rw [thetaDist_eq_of_ne θ h, thetaDist_eq_of_ne θ h.symm, PiNat.firstDiff_comm]

lemma thetaDist_nonneg {E : ℕ → Type*} {θ : ℝ} (hθ : 0 ≤ θ) (x y : ∀ n, E n) :
    0 ≤ thetaDist θ x y := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · simp [thetaDist_eq_of_ne θ h, pow_nonneg hθ]

lemma thetaDist_le_one {E : ℕ → Type*} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x y : ∀ n, E n) :
    thetaDist θ x y ≤ 1 := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · rw [thetaDist_eq_of_ne θ h]
    exact pow_le_one₀ hθ0 hθ1

theorem thetaDist_triangle_nonarch {E : ℕ → Type*} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (x y z : ∀ n, E n) :
    thetaDist θ x z ≤ max (thetaDist θ x y) (thetaDist θ y z) := by
  rcases eq_or_ne x z with rfl | hxz
  · simp [thetaDist_nonneg hθ0.le]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rcases eq_or_ne y z with rfl | hyz
  · simp
  rw [thetaDist_eq_of_ne θ hxz, thetaDist_eq_of_ne θ hxy, thetaDist_eq_of_ne θ hyz, le_max_iff]
  rcases min_le_iff.1 (PiNat.min_firstDiff_le x y z hxz) with h1 | h2
  · exact Or.inl (pow_le_pow_of_le_one hθ0.le hθ1 h1)
  · exact Or.inr (pow_le_pow_of_le_one hθ0.le hθ1 h2)

theorem thetaDist_triangle {E : ℕ → Type*} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (x y z : ∀ n, E n) :
    thetaDist θ x z ≤ thetaDist θ x y + thetaDist θ y z :=
  (thetaDist_triangle_nonarch hθ0 hθ1 x y z).trans
    (max_le_add_of_nonneg (thetaDist_nonneg hθ0.le _ _) (thetaDist_nonneg hθ0.le _ _))

theorem eq_of_thetaDist_eq_zero {E : ℕ → Type*} {θ : ℝ} (hθ0 : 0 < θ)
    (x y : ∀ n, E n) (h : thetaDist θ x y = 0) : x = y := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  · rw [thetaDist_eq_of_ne θ hne] at h
    exact absurd h (pow_ne_zero _ hθ0.ne')

theorem mem_cylinder_iff_thetaDist_le {E : ℕ → Type*} {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {x y : ∀ n, E n} {n : ℕ} :
    y ∈ PiNat.cylinder x n ↔ thetaDist θ y x ≤ θ ^ n := by
  rcases eq_or_ne y x with rfl | hne
  · simp [pow_nonneg hθ.1.le]
  suffices (∀ i : ℕ, i < n → y i = x i) ↔ n ≤ PiNat.firstDiff y x by
    simpa [thetaDist_eq_of_ne θ hne, pow_le_pow_iff_right_of_lt_one₀ hθ.1 hθ.2]
  constructor
  · intro hy
    by_contra! H
    exact PiNat.apply_firstDiff_ne hne (hy _ H)
  · intro h i hi
    exact PiNat.apply_eq_of_lt_firstDiff (hi.trans_le h)

theorem apply_eq_of_thetaDist_lt {E : ℕ → Type*} {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {x y : ∀ n, E n} {n : ℕ} (h : thetaDist θ x y < θ ^ n) {i : ℕ} (hi : i ≤ n) :
    x i = y i := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  have hlt : n < PiNat.firstDiff x y := by
    simpa [thetaDist_eq_of_ne θ hne, pow_lt_pow_iff_right_of_lt_one₀ hθ.1 hθ.2] using h
  exact PiNat.apply_eq_of_lt_firstDiff (hi.trans_lt hlt)

/-- Metric space structure on `Π n, E n` given by $d_\theta(x,y) = \theta^{t(x,y)}$ for
$\theta \in (0, 1)$, whose underlying uniform space is definitionally `Pi.uniformSpace`. -/
@[instance_reducible, expose] def piThetaMetricSpace {E : ℕ → Type*} [∀ n, UniformSpace (E n)]
    (h : ∀ n, uniformity (E n) = 𝓟 SetRel.id) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    MetricSpace (∀ n, E n) where
  dist := thetaDist θ
  dist_self := thetaDist_self θ
  dist_comm := thetaDist_comm θ
  dist_triangle := thetaDist_triangle hθ.1 hθ.2.le
  eq_of_dist_eq_zero := eq_of_thetaDist_eq_zero hθ.1 _ _
  toUniformSpace := Pi.uniformSpace _
  uniformity_dist := by
    simp only [Pi.uniformity, h, SetRel.id, comap_principal, preimage_ofPred_eq]
    apply le_antisymm
    · simp only [le_iInf_iff, le_principal_iff]
      intro ε εpos
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one εpos hθ.2
      apply @mem_iInf_of_iInter _ _ _ _ _ (Finset.range n).finite_toSet fun i =>
        {p : (∀ n, E n) × (∀ n, E n) | p.fst i = p.snd i}
      · simp only [mem_principal, ofPred_subset_ofPred, imp_self, imp_true_iff]
      · rintro ⟨x, y⟩ hxy
        simp only [Finset.mem_coe, Finset.mem_range, iInter_coe_set, mem_iInter, mem_ofPred_eq]
          at hxy
        apply lt_of_le_of_lt _ hn
        rw [← mem_cylinder_iff_thetaDist_le hθ, PiNat.mem_cylinder_iff]
        exact hxy
    · simp only [le_iInf_iff, le_principal_iff]
      intro n
      refine mem_iInf_of_mem (θ ^ n) ?_
      refine mem_iInf_of_mem (pow_pos hθ.1 n) ?_
      simp only [mem_principal, ofPred_subset_ofPred, Prod.forall]
      intro x y hxy
      exact apply_eq_of_thetaDist_lt hθ hxy le_rfl

/-- Symbolic $\theta$-metric on $X_S$, induced from `piThetaMetricSpace` so its uniform and
topological structures are definitionally `Subtype.uniformSpace` and `Subtype.topologicalSpace`. -/
@[instance_reducible, expose] def sGapMetricSpace (S : Set ℕ) (θ : ℝ)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : MetricSpace (SGapSpace S) :=
  MetricSpace.induced Subtype.val Subtype.val_injective
    (piThetaMetricSpace (fun _ => DiscreteUniformity.eq_principal_setRelId Bool) θ hθ)

lemma sGapMetricSpace_dist (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (x y : SGapSpace S) :
    @dist (SGapSpace S) (sGapMetricSpace S θ hθ).toDist x y =
      thetaDist θ (x : ℕ → Bool) (y : ℕ → Bool) := rfl

/-- Bounded $\theta$-Hölder predicate $f \in C^\theta(X_S)$ with respect to `sGapMetricSpace`. -/
@[expose] def IsSGapHolder (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (f : SGapSpace S → ℝ) : Prop :=
  @Dynamics.IsMetricHolder (SGapSpace S) (sGapMetricSpace S θ hθ).toPseudoMetricSpace 1 f

lemma isSGapHolder_def (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (f : SGapSpace S → ℝ) :
    IsSGapHolder S θ hθ f =
      @Dynamics.IsMetricHolder (SGapSpace S) (sGapMetricSpace S θ hθ).toPseudoMetricSpace 1 f :=
  rfl

/-- Uniform supremum norm $\|f\|_\infty = \sup_{x \in X_S} |f(x)|$. -/
@[expose] def sGapSupNorm (S : Set ℕ) (f : SGapSpace S → ℝ) : ℝ :=
  Dynamics.metricSupNormOn Set.univ f

/-- Symbolic $\theta$-Hölder seminorm $|f|_\theta = \sup_{x \ne y} |f(x)-f(y)| / d_\theta(x,y)$. -/
@[expose] def sGapHolderSeminorm (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (f : SGapSpace S → ℝ) : ℝ :=
  @Dynamics.metricHolderSeminormOn (SGapSpace S) (sGapMetricSpace S θ hθ).toPseudoMetricSpace
    1 Set.univ f

/-- Symbolic $\theta$-Hölder Banach norm $\|f\|_\theta = \|f\|_\infty + |f|_\theta$. -/
@[expose] def sGapHolderNorm (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (f : SGapSpace S → ℝ) : ℝ :=
  @Dynamics.metricHolderNormOn (SGapSpace S) (sGapMetricSpace S θ hθ).toPseudoMetricSpace
    1 Set.univ f

lemma sGapHolderNorm_eq (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (f : SGapSpace S → ℝ) :
    sGapHolderNorm S θ hθ f = sGapSupNorm S f + sGapHolderSeminorm S θ hθ f := rfl

theorem IsSGapHolder.continuous {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f) : Continuous f := by
  let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
  exact continuousOn_univ.mp hf.continuousOn

/-! ### The induced renewal shift $Y_S = S^{\mathbb{N}_0}$, coding $\pi$, and tower lift -/

/-- The induced countable-state renewal full shift space $Y_S = S^{\mathbb{N}_0}$. -/
abbrev RenewalSpace (S : Set ℕ) : Type := ℕ → ↥S

/-- The left shift $\sigma : Y_S \to Y_S$ on the induced renewal shift. -/
@[expose] def renewalShift (S : Set ℕ) : RenewalSpace S → RenewalSpace S :=
  TauCeti.Probability.shift (↥S)

@[simp]
lemma renewalShift_apply (S : Set ℕ) (y : RenewalSpace S) (k : ℕ) :
    renewalShift S y k = y (k + 1) := rfl

@[simp]
lemma renewalShift_iterate_apply (S : Set ℕ) (n k : ℕ) (y : RenewalSpace S) :
    (renewalShift S)^[n] y k = y (k + n) :=
  TauCeti.Probability.shift_iterate_apply n k y

theorem continuous_renewalShift (S : Set ℕ) : Continuous (renewalShift S) :=
  continuous_pi fun k => continuous_apply (k + 1)

theorem measurable_renewalShift (S : Set ℕ) : Measurable (renewalShift S) :=
  TauCeti.Probability.measurable_shift

/-- Symbolic $\theta$-metric on $Y_S = S^{\mathbb{N}_0}$, compatible with `Pi.uniformSpace`. -/
@[instance_reducible, expose] def renewalMetricSpace (S : Set ℕ) (θ : ℝ)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : MetricSpace (RenewalSpace S) :=
  piThetaMetricSpace
    (fun _ => by
      rw [uniformity_subtype, DiscreteUniformity.eq_principal_setRelId ℕ, comap_principal]
      congr 1
      ext ⟨a, b⟩
      simp [SetRel.id, Subtype.ext_iff])
    θ hθ

lemma renewalMetricSpace_dist (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (y z : RenewalSpace S) :
    @dist (RenewalSpace S) (renewalMetricSpace S θ hθ).toDist y z = thetaDist θ y z := rfl

/-- Bounded $\theta$-Hölder predicate $H \in C^\theta(Y_S)$ with respect to `renewalMetricSpace`. -/
@[expose] def IsRenewalHolder (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (H : RenewalSpace S → ℝ) : Prop :=
  @Dynamics.IsMetricHolder (RenewalSpace S) (renewalMetricSpace S θ hθ).toPseudoMetricSpace 1 H

/-- Uniform supremum norm $\|H\|_\infty$ on $Y_S$. -/
@[expose] def renewalSupNorm (S : Set ℕ) (H : RenewalSpace S → ℝ) : ℝ :=
  Dynamics.metricSupNormOn Set.univ H

/-- Symbolic $\theta$-Hölder seminorm $|H|_\theta$ on $Y_S$. -/
@[expose] def renewalHolderSeminorm (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (H : RenewalSpace S → ℝ) : ℝ :=
  @Dynamics.metricHolderSeminormOn (RenewalSpace S) (renewalMetricSpace S θ hθ).toPseudoMetricSpace
    1 Set.univ H

/-- Symbolic $\theta$-Hölder norm $\|H\|_\theta = \|H\|_\infty + |H|_\theta$ on $Y_S$. -/
@[expose] def renewalHolderNorm (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (H : RenewalSpace S → ℝ) : ℝ :=
  @Dynamics.metricHolderNormOn (RenewalSpace S) (renewalMetricSpace S θ hθ).toPseudoMetricSpace
    1 Set.univ H

lemma renewalHolderNorm_eq (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (H : RenewalSpace S → ℝ) :
    renewalHolderNorm S θ hθ H = renewalSupNorm S H + renewalHolderSeminorm S θ hθ H := rfl

/-- Cumulative index of the $k$-th occurrence of `1` in $\pi(y) = 10^{y_0}10^{y_1}\cdots$. -/
@[expose] def renewalBlockStart (S : Set ℕ) (y : RenewalSpace S) : ℕ → ℕ
  | 0 => 0
  | k + 1 => renewalBlockStart S y k + ((y k : ℕ) + 1)

@[simp]
lemma renewalBlockStart_zero (S : Set ℕ) (y : RenewalSpace S) :
    renewalBlockStart S y 0 = 0 := rfl

@[simp]
lemma renewalBlockStart_succ (S : Set ℕ) (y : RenewalSpace S) (k : ℕ) :
    renewalBlockStart S y (k + 1) = renewalBlockStart S y k + ((y k : ℕ) + 1) := rfl

theorem renewalBlockStart_strictMono (S : Set ℕ) (y : RenewalSpace S) :
    StrictMono (renewalBlockStart S y) :=
  strictMono_nat_of_lt_succ fun k => by simp

lemma le_renewalBlockStart (S : Set ℕ) (y : RenewalSpace S) (k : ℕ) :
    k ≤ renewalBlockStart S y k :=
  (renewalBlockStart_strictMono S y).id_le k

lemma renewalBlockStart_shift (S : Set ℕ) (y : RenewalSpace S) (k : ℕ) :
    renewalBlockStart S y (k + 1) =
      ((y 0 : ℕ) + 1) + renewalBlockStart S (renewalShift S y) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [renewalBlockStart_succ, renewalShift_apply] at ih ⊢
    omega

/-- Underlying binary sequence $\pi(y) = 10^{y_0}10^{y_1}\cdots \in \{0,1\}^{\mathbb{N}_0}$. -/
@[expose] def renewalEncodeSeq (S : Set ℕ) (y : RenewalSpace S) (n : ℕ) : Bool :=
  @decide (∃ k ≤ n, renewalBlockStart S y k = n) (Classical.propDecidable _)

lemma renewalEncodeSeq_eq_true_iff {S : Set ℕ} {y : RenewalSpace S} {n : ℕ} :
    renewalEncodeSeq S y n = true ↔ ∃ k, renewalBlockStart S y k = n := by
  simp only [renewalEncodeSeq, decide_eq_true_eq]
  exact ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k, hk ▸ le_renewalBlockStart S y k, hk⟩⟩

@[simp]
lemma renewalEncodeSeq_zero (S : Set ℕ) (y : RenewalSpace S) :
    renewalEncodeSeq S y 0 = true :=
  renewalEncodeSeq_eq_true_iff.mpr ⟨0, rfl⟩

lemma renewalEncodeSeq_of_lt_first_return {S : Set ℕ} {y : RenewalSpace S} {j : ℕ}
    (hj0 : 0 < j) (hj1 : j < (y 0 : ℕ) + 1) :
    renewalEncodeSeq S y j = false := by
  rw [Bool.eq_false_iff, ne_eq, renewalEncodeSeq_eq_true_iff]
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · simp at hk; omega
  · have hge : (y 0 : ℕ) + 1 ≤ renewalBlockStart S y (k + 1) := by
      rw [renewalBlockStart_shift]; omega
    omega

lemma renewalEncodeSeq_first_return (S : Set ℕ) (y : RenewalSpace S) :
    renewalEncodeSeq S y ((y 0 : ℕ) + 1) = true :=
  renewalEncodeSeq_eq_true_iff.mpr ⟨1, by simp⟩

lemma shift_first_return_renewalEncodeSeq (S : Set ℕ) (y : RenewalSpace S) :
    SymbolicDynamics.FullShift.shift ((y 0 : ℕ) + 1) (renewalEncodeSeq S y) =
      renewalEncodeSeq S (renewalShift S y) := by
  ext n
  rw [Bool.eq_iff_iff]
  simp only [SymbolicDynamics.FullShift.shift_apply, add_comm ((y 0 : ℕ) + 1),
    renewalEncodeSeq_eq_true_iff]
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · simp at hk
    · rw [renewalBlockStart_shift] at hk
      exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [renewalBlockStart_shift, hk, Nat.add_comm]⟩

theorem renewalEncodeSeq_mem_sGapSet (S : Set ℕ) (y : RenewalSpace S) :
    renewalEncodeSeq S y ∈ sGapSet S := by
  intro i j hij hxi hxj hmid
  obtain ⟨ki, rfl⟩ := renewalEncodeSeq_eq_true_iff.mp hxi
  obtain ⟨kj, rfl⟩ := renewalEncodeSeq_eq_true_iff.mp hxj
  have hki_lt : ki < kj := (renewalBlockStart_strictMono S y).lt_iff_lt.mp hij
  have hkj_eq : kj = ki + 1 := by
    by_contra hne
    have hgt : ki + 1 < kj := by omega
    have h1 := (renewalBlockStart_strictMono S y) (Nat.lt_succ_self ki)
    have h2 := (renewalBlockStart_strictMono S y) hgt
    have ht : renewalEncodeSeq S y (renewalBlockStart S y (ki + 1)) = true :=
      renewalEncodeSeq_eq_true_iff.mpr ⟨ki + 1, rfl⟩
    rw [hmid _ h1 h2] at ht
    cases ht
  subst hkj_eq
  simp only [renewalBlockStart_succ]
  have hsub : renewalBlockStart S y ki + ((y ki : ℕ) + 1) - renewalBlockStart S y ki - 1 =
      (y ki : ℕ) := by omega
  rw [hsub]
  exact (y ki).2

/-- The renewal coding map $\pi : Y_S \to X_S$, $\pi(y) = 10^{y_0}10^{y_1}10^{y_2}\cdots$. -/
@[expose] def renewalEncode (S : Set ℕ) (y : RenewalSpace S) : SGapSpace S :=
  ⟨renewalEncodeSeq S y, renewalEncodeSeq_mem_sGapSet S y⟩

@[simp]
lemma coe_renewalEncode (S : Set ℕ) (y : RenewalSpace S) :
    (renewalEncode S y : ℕ → Bool) = renewalEncodeSeq S y := rfl

lemma renewalEncode_mem_cylinderOne (S : Set ℕ) (y : RenewalSpace S) :
    renewalEncode S y ∈ cylinderOne S :=
  renewalEncodeSeq_zero S y

/-- The first-return time $\tau(y) = y_0 + 1$ to $E = [1]$ under $\pi$. -/
@[expose] def returnTime (S : Set ℕ) (y : RenewalSpace S) : ℕ :=
  (y 0 : ℕ) + 1

lemma returnTime_def (S : Set ℕ) (y : RenewalSpace S) :
    returnTime S y = (y 0 : ℕ) + 1 := rfl

lemma returnTime_pos (S : Set ℕ) (y : RenewalSpace S) : 0 < returnTime S y :=
  Nat.succ_pos _

lemma one_le_returnTime (S : Set ℕ) (y : RenewalSpace S) : 1 ≤ returnTime S y :=
  Nat.succ_le_succ (Nat.zero_le _)

@[simp]
lemma sGapShift_returnTime_renewalEncode (S : Set ℕ) (y : RenewalSpace S) :
    (sGapShift S)^[returnTime S y] (renewalEncode S y) =
      renewalEncode S (renewalShift S y) := by
  ext k
  have h := congrFun (shift_first_return_renewalEncodeSeq S y) k
  simp only [sGapShift_iterate_apply, coe_renewalEncode, returnTime,
    SymbolicDynamics.FullShift.shift_apply] at h ⊢
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

theorem renewalEncode_injective (S : Set ℕ) : Function.Injective (renewalEncode S) := by
  have h0_eq : ∀ {y z : RenewalSpace S}, renewalEncode S y = renewalEncode S z → y 0 = z 0 := by
    intro y z h
    have hseq : renewalEncodeSeq S y = renewalEncodeSeq S z := congrArg Subtype.val h
    have h1 : renewalEncodeSeq S y ((y 0 : ℕ) + 1) = true := renewalEncodeSeq_first_return S y
    rw [hseq] at h1
    by_contra hne
    have hval : (y 0 : ℕ) ≠ (z 0 : ℕ) := fun hv => hne (Subtype.ext hv)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hfalse := renewalEncodeSeq_of_lt_first_return (y := z)
        (Nat.succ_pos _) (Nat.succ_lt_succ hlt)
      rw [h1] at hfalse; cases hfalse
    · have h2 : renewalEncodeSeq S z ((z 0 : ℕ) + 1) = true := renewalEncodeSeq_first_return S z
      rw [← hseq] at h2
      have hfalse := renewalEncodeSeq_of_lt_first_return (y := y)
        (Nat.succ_pos _) (Nat.succ_lt_succ hgt)
      rw [h2] at hfalse; cases hfalse
  intro y z h
  ext k
  induction k generalizing y z with
  | zero => exact congrArg Subtype.val (h0_eq h)
  | succ k ih =>
    have hrt : returnTime S y = returnTime S z := by simp [returnTime, h0_eq h]
    have hsh : renewalEncode S (renewalShift S y) = renewalEncode S (renewalShift S z) := by
      rw [← sGapShift_returnTime_renewalEncode S y, ← sGapShift_returnTime_renewalEncode S z,
        hrt, h]
    exact ih hsh

theorem renewalBlockStart_congr {S : Set ℕ} {y z : RenewalSpace S} {n : ℕ}
    (h : ∀ i < n, y i = z i) :
    ∀ k ≤ n, renewalBlockStart S y k = renewalBlockStart S z k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [renewalBlockStart_succ, renewalBlockStart_succ,
      renewalBlockStart_congr h k (Nat.le_of_succ_le hk), h k (Nat.lt_of_succ_le hk)]

theorem renewalEncodeSeq_eq_of_prefix_eq {S : Set ℕ} {y z : RenewalSpace S} {n : ℕ}
    (h : ∀ i < n, y i = z i) {m : ℕ} (hm : m < renewalBlockStart S y n) :
    renewalEncodeSeq S y m = renewalEncodeSeq S z m := by
  rw [Bool.eq_iff_iff]
  simp only [renewalEncodeSeq_eq_true_iff]
  have hbs : renewalBlockStart S y n = renewalBlockStart S z n :=
    renewalBlockStart_congr h n le_rfl
  constructor
  · rintro ⟨k, hk⟩
    have hkn : k < n := (renewalBlockStart_strictMono S y).lt_iff_lt.mp (hk.symm ▸ hm)
    exact ⟨k, by rw [← renewalBlockStart_congr h k (le_of_lt hkn), hk]⟩
  · rintro ⟨k, hk⟩
    have hkn : k < n :=
      (renewalBlockStart_strictMono S z).lt_iff_lt.mp (hk.symm ▸ hbs ▸ hm)
    exact ⟨k, by rw [renewalBlockStart_congr h k (le_of_lt hkn), hk]⟩

theorem continuous_renewalEncode (S : Set ℕ) : Continuous (renewalEncode S) := by
  refine Continuous.subtype_mk (continuous_pi fun m => ?_) _
  rw [continuous_iff_continuousAt]
  intro y
  have hopen : IsOpen {z : RenewalSpace S | ∀ i < m + 1, z i = y i} := by
    have heq : {z : RenewalSpace S | ∀ i < m + 1, z i = y i} =
        (Finset.range (m + 1) : Set ℕ).pi (fun i => {y i}) := by
      ext z; simp [Set.mem_pi]
    rw [heq]
    exact isOpen_set_pi (Finset.range (m + 1)).finite_toSet fun _ _ => isOpen_discrete _
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [hopen.mem_nhds (fun _ _ => rfl)] with z hz
  have hm : m < renewalBlockStart S z (m + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self m) (le_renewalBlockStart S z (m + 1))
  exact (renewalEncodeSeq_eq_of_prefix_eq hz hm).symm

theorem measurable_renewalEncode (S : Set ℕ) : Measurable (renewalEncode S) :=
  (continuous_renewalEncode S).measurable

theorem measurable_returnTime (S : Set ℕ) : Measurable (returnTime S) := by
  have h0 : Measurable (fun y : RenewalSpace S => (y 0 : ℕ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply 0)
  exact h0.add measurable_const

/-- The induced return sum $F_f(y) = \sum_{j=0}^{\tau(y)-1} f(\sigma^j \pi(y))$. -/
@[expose] def returnSum {S : Set ℕ} (f : SGapSpace S → ℝ) (y : RenewalSpace S) : ℝ :=
  ∑ j ∈ Finset.range (returnTime S y), f ((sGapShift S)^[j] (renewalEncode S y))

lemma returnSum_def {S : Set ℕ} (f : SGapSpace S → ℝ) (y : RenewalSpace S) :
    returnSum f y =
      ∑ j ∈ Finset.range (returnTime S y), f ((sGapShift S)^[j] (renewalEncode S y)) := rfl

/-- Unnormalized tower kernel $y \mapsto \sum_{j=0}^{\tau(y)-1} \delta_{\sigma^j \pi(y)}$. -/
@[expose] def towerKernel {S : Set ℕ} (y : RenewalSpace S) : Measure (SGapSpace S) :=
  ∑ j ∈ Finset.range (returnTime S y), Measure.dirac ((sGapShift S)^[j] (renewalEncode S y))

theorem measurable_towerKernel (S : Set ℕ) : Measurable (@towerKernel S) := by
  have hpiece : ∀ n : ℕ, Measurable (fun y : RenewalSpace S =>
      ∑ j ∈ Finset.range (n + 1), Measure.dirac ((sGapShift S)^[j] (renewalEncode S y))) := by
    intro n
    refine Finset.measurable_sum _ fun j _ => ?_
    exact Measure.measurable_dirac.comp
      (((measurable_sGapShift S).iterate j).comp (measurable_renewalEncode S))
  intro s hs
  have hpre : (@towerKernel S) ⁻¹' s =
      ⋃ n : ℕ, ({y : RenewalSpace S | returnTime S y = n + 1} ∩
        (fun y : RenewalSpace S => ∑ j ∈ Finset.range (n + 1),
          Measure.dirac ((sGapShift S)^[j] (renewalEncode S y))) ⁻¹' s) := by
    ext y
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, towerKernel]
    exact ⟨fun hy => ⟨(y 0 : ℕ), rfl, hy⟩, fun ⟨n, hn, hy⟩ => by rwa [hn]⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n =>
    (measurable_returnTime S (measurableSet_singleton (n + 1))).inter (hpiece n hs)

lemma towerKernel_apply (S : Set ℕ) (y : RenewalSpace S) {A : Set (SGapSpace S)}
    (hA : MeasurableSet A) :
    towerKernel y A =
      ∑ j ∈ Finset.range (returnTime S y),
        A.indicator 1 ((sGapShift S)^[j] (renewalEncode S y)) := by
  dsimp [towerKernel]
  induction Finset.range (returnTime S y) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply,
      Measure.dirac_apply' _ hA, ih]

@[simp]
lemma towerKernel_univ (S : Set ℕ) (y : RenewalSpace S) :
    towerKernel y Set.univ = (returnTime S y : ℝ≥0∞) := by
  rw [towerKernel_apply S y MeasurableSet.univ]
  simp

lemma towerKernel_zeroSeq (S : Set ℕ) (y : RenewalSpace S) :
    towerKernel y {zeroSeq S} = 0 := by
  rw [towerKernel_apply S y (measurableSet_singleton _), Finset.sum_eq_zero]
  intro j hj
  rw [Finset.mem_range] at hj
  refine indicator_of_notMem ?_ _
  rw [mem_singleton_iff]
  intro hEq
  have hcoord : (((sGapShift S)^[j] (renewalEncode S y) : SGapSpace S) : ℕ → Bool)
      (returnTime S y - j) = (zeroSeq S : ℕ → Bool) (returnTime S y - j) := by
    rw [hEq]
  simp only [sGapShift_iterate_apply, coe_renewalEncode, coe_zeroSeq] at hcoord
  have hadd : returnTime S y - j + j = returnTime S y := Nat.sub_add_cancel (le_of_lt hj)
  rw [hadd] at hcoord
  have h1 : renewalEncodeSeq S y (returnTime S y) = true :=
    renewalEncodeSeq_first_return S y
  rw [hcoord] at h1
  cases h1

lemma towerKernel_cylinderOne (S : Set ℕ) (y : RenewalSpace S) :
    towerKernel y (cylinderOne S) = 1 := by
  rw [towerKernel_apply S y (measurableSet_cylinderOne S), Finset.sum_eq_single 0]
  · simp [renewalEncode_mem_cylinderOne S y]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    refine indicator_of_notMem ?_ _
    simp only [mem_cylinderOne_iff, sGapShift_iterate_apply, zero_add, coe_renewalEncode]
    have hfalse := renewalEncodeSeq_of_lt_first_return (y := y) (Nat.pos_of_ne_zero hne) hj
    rw [hfalse]
    decide
  · intro h0
    exact absurd (Finset.mem_range.mpr (returnTime_pos S y)) h0

/-- The tower lift $L(\nu)$ on $X_S$ of a measure $\nu$ on $Y_S$ with finite mean return time
$m_\nu = \int \tau\,d\nu < \infty$. -/
@[expose] def towerLift {S : Set ℕ} (ν : Measure (RenewalSpace S)) : Measure (SGapSpace S) :=
  (ENNReal.ofReal (∫ y, (returnTime S y : ℝ) ∂ν))⁻¹ • (ν.bind (@towerKernel S))

lemma towerLift_apply {S : Set ℕ} (ν : Measure (RenewalSpace S)) {A : Set (SGapSpace S)}
    (hA : MeasurableSet A) :
    towerLift ν A =
      (ENNReal.ofReal (∫ y, (returnTime S y : ℝ) ∂ν))⁻¹ * ∫⁻ y, towerKernel y A ∂ν := by
  simp [towerLift, Measure.bind_apply hA (measurable_towerKernel S).aemeasurable]

theorem one_le_integral_returnTime {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    1 ≤ ∫ y, (returnTime S y : ℝ) ∂ν := by
  have h1 : (∫ _ : RenewalSpace S, (1 : ℝ) ∂ν) ≤ ∫ y, (returnTime S y : ℝ) ∂ν := by
    refine integral_mono (integrable_const 1) hm fun y => ?_
    exact_mod_cast one_le_returnTime S y
  simpa using h1

theorem isProbabilityMeasure_towerLift {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    IsProbabilityMeasure (towerLift ν) := by
  refine ⟨?_⟩
  rw [towerLift_apply ν MeasurableSet.univ]
  have hlint : (∫⁻ y, towerKernel y Set.univ ∂ν) =
      ENNReal.ofReal (∫ y, (returnTime S y : ℝ) ∂ν) := by
    simp only [towerKernel_univ]
    have hnn : 0 ≤ᵐ[ν] fun y => (returnTime S y : ℝ) :=
      ae_of_all _ fun y => Nat.cast_nonneg _
    rw [ofReal_integral_eq_lintegral_ofReal hm hnn]
    congr 1 with y
    exact (ENNReal.ofReal_natCast _).symm
  have hm_pos : 0 < ∫ y, (returnTime S y : ℝ) ∂ν :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm)
  have hm_top : ENNReal.ofReal (∫ y, (returnTime S y : ℝ) ∂ν) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm_ne0 : ENNReal.ofReal (∫ y, (returnTime S y : ℝ) ∂ν) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hm_pos).ne'
  rw [hlint, ENNReal.inv_mul_cancel hm_ne0 hm_top]

lemma towerLift_zeroSeq_eq_zero {S : Set ℕ} (ν : Measure (RenewalSpace S)) :
    towerLift ν {zeroSeq S} = 0 := by
  rw [towerLift_apply ν (measurableSet_singleton _)]
  simp [towerKernel_zeroSeq]

lemma towerLift_cylinderOne {S : Set ℕ} (ν : Measure (RenewalSpace S)) [IsProbabilityMeasure ν] :
    towerLift ν (cylinderOne S) = (ENNReal.ofReal (∫ y, (returnTime S y : ℝ) ∂ν))⁻¹ := by
  rw [towerLift_apply ν (measurableSet_cylinderOne S)]
  simp [towerKernel_cylinderOne]

theorem measurePreserving_sGapShift_towerLift {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    MeasurePreserving (sGapShift S) (towerLift ν) (towerLift ν) := by
  have : IsProbabilityMeasure (towerLift ν) := isProbabilityMeasure_towerLift hm
  refine ⟨measurable_sGapShift S, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_sGapShift S) hA,
    towerLift_apply ν ((measurable_sGapShift S) hA), towerLift_apply ν hA]
  congr 1
  have hstep : ∀ y : RenewalSpace S,
      towerKernel y ((sGapShift S) ⁻¹' A) + A.indicator 1 (renewalEncode S y) =
        towerKernel y A + A.indicator 1 (renewalEncode S (renewalShift S y)) := by
    intro y
    rw [towerKernel_apply S y ((measurable_sGapShift S) hA), towerKernel_apply S y hA]
    have hterm : ∀ j : ℕ,
        ((sGapShift S) ⁻¹' A).indicator (1 : SGapSpace S → ℝ≥0∞)
          ((sGapShift S)^[j] (renewalEncode S y)) =
        A.indicator (1 : SGapSpace S → ℝ≥0∞) ((sGapShift S)^[j + 1] (renewalEncode S y)) := by
      intro j
      rw [Function.iterate_succ_apply' (sGapShift S)]
      rfl
    simp_rw [hterm]
    have hsplit_lhs :
        (∑ j ∈ Finset.range (returnTime S y),
          A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[j + 1] (renewalEncode S y))) +
          A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[0] (renewalEncode S y)) =
        ∑ j ∈ Finset.range (returnTime S y + 1),
          A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[j] (renewalEncode S y)) := by
      rw [Finset.sum_range_succ']
    have hsplit_rhs :
        (∑ j ∈ Finset.range (returnTime S y),
          A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[j] (renewalEncode S y))) +
          A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[returnTime S y] (renewalEncode S y)) =
        ∑ j ∈ Finset.range (returnTime S y + 1),
          A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[j] (renewalEncode S y)) := by
      rw [Finset.sum_range_succ]
    calc
      (∑ j ∈ Finset.range (returnTime S y),
          A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[j + 1] (renewalEncode S y))) +
          A.indicator (fun _ => (1 : ℝ≥0∞)) (renewalEncode S y)
        = ∑ j ∈ Finset.range (returnTime S y + 1),
            A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[j] (renewalEncode S y)) := hsplit_lhs
      _ = (∑ j ∈ Finset.range (returnTime S y),
            A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[j] (renewalEncode S y))) +
          A.indicator (fun _ => (1 : ℝ≥0∞))
            ((sGapShift S)^[returnTime S y] (renewalEncode S y)) := hsplit_rhs.symm
      _ = (∑ j ∈ Finset.range (returnTime S y),
            A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[j] (renewalEncode S y))) +
          A.indicator (fun _ => (1 : ℝ≥0∞)) (renewalEncode S (renewalShift S y)) := by
        rw [sGapShift_returnTime_renewalEncode]
  have hmeas_ind : Measurable (fun y : RenewalSpace S =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (renewalEncode S y)) :=
    (measurable_const.indicator hA).comp (measurable_renewalEncode S)
  have hmeas_tk_pre : Measurable (fun y : RenewalSpace S =>
      towerKernel y ((sGapShift S) ⁻¹' A)) :=
    (Measure.measurable_coe ((measurable_sGapShift S) hA)).comp (measurable_towerKernel S)
  have hmeas_tk : Measurable (fun y : RenewalSpace S => towerKernel y A) :=
    (Measure.measurable_coe hA).comp (measurable_towerKernel S)
  have hshift_eq :
      (∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) (renewalEncode S (renewalShift S y)) ∂ν) =
        ∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) (renewalEncode S y) ∂ν := by
    have h1 := lintegral_map (μ := ν) hmeas_ind (measurable_renewalShift S)
    rw [hν.map_eq] at h1
    exact h1.symm
  have hfin : (∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) (renewalEncode S y) ∂ν) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top ν Set.univ) ?_
    calc
      (∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) (renewalEncode S y) ∂ν)
        ≤ ∫⁻ _ : RenewalSpace S, (1 : ℝ≥0∞) ∂ν :=
          lintegral_mono fun y => indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
      _ = ν Set.univ := by simp
  have hsum :
      (∫⁻ y, towerKernel y ((sGapShift S) ⁻¹' A) ∂ν) +
        (∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) (renewalEncode S y) ∂ν) =
      (∫⁻ y, towerKernel y A ∂ν) +
        (∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) (renewalEncode S (renewalShift S y)) ∂ν) := by
    rw [← lintegral_add_left hmeas_tk_pre, ← lintegral_add_left hmeas_tk]
    exact lintegral_congr hstep
  rw [hshift_eq] at hsum
  exact (ENNReal.add_left_inj hfin).mp hsum

theorem integral_towerLift {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    {f : SGapSpace S → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) :
    ∫ x, f x ∂(towerLift ν) =
      (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ * ∫ y, returnSum f y ∂ν := by
  have : IsProbabilityMeasure (towerLift ν) := isProbabilityMeasure_towerLift hm
  have hm_pos : 0 < ∫ y, (returnTime S y : ℝ) ∂ν :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hf_bdd (zeroSeq S))
  have hmeas_sum : ∀ g : SGapSpace S → ℝ, Measurable g → Measurable (returnSum g) := by
    intro g hg_meas
    have hpiece : ∀ n : ℕ, Measurable (fun y : RenewalSpace S =>
        ∑ j ∈ Finset.range (n + 1), g ((sGapShift S)^[j] (renewalEncode S y))) := fun n =>
      Finset.measurable_sum _ fun j _ =>
        hg_meas.comp (((measurable_sGapShift S).iterate j).comp (measurable_renewalEncode S))
    refine measurable_of_Ioi fun c => ?_
    have hpre : (returnSum g) ⁻¹' Set.Ioi c =
        ⋃ n : ℕ, ({y : RenewalSpace S | returnTime S y = n + 1} ∩
          (fun y : RenewalSpace S => ∑ j ∈ Finset.range (n + 1),
            g ((sGapShift S)^[j] (renewalEncode S y))) ⁻¹' Set.Ioi c) := by
      ext y
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_inter_iff, mem_ofPred_eq, returnSum]
      exact ⟨fun hy => ⟨(y 0 : ℕ), rfl, hy⟩, fun ⟨n, hn, hy⟩ => by rwa [hn]⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun n =>
      (measurable_returnTime S (measurableSet_singleton (n + 1))).inter
        (hpiece n measurableSet_Ioi)
  have h_nonneg : ∀ g : SGapSpace S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ M) →
      ∫ x, g x ∂(towerLift ν) = (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ * ∫ y, returnSum g y ∂ν := by
    intro g hg_meas hg0 hgM
    have hG_meas : Measurable (returnSum g) := hmeas_sum g hg_meas
    have hG_int : Integrable (returnSum g) ν := by
      refine Integrable.mono' (hm.const_mul M) hG_meas.aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, returnSum_def,
        abs_of_nonneg (Finset.sum_nonneg fun j _ => hg0 _)]
      calc
        ∑ j ∈ Finset.range (returnTime S y), g ((sGapShift S)^[j] (renewalEncode S y))
          ≤ ∑ _ ∈ Finset.range (returnTime S y), M := Finset.sum_le_sum fun j _ => hgM _
        _ = M * (returnTime S y : ℝ) := by simp [mul_comm]
    have hG_nn : 0 ≤ᵐ[ν] returnSum g :=
      ae_of_all _ fun y => by rw [returnSum_def]; exact Finset.sum_nonneg fun j _ => hg0 _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hg_meas.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hG_nn hG_meas.aestronglyMeasurable]
    have hbind : (∫⁻ x, ENNReal.ofReal (g x) ∂(towerLift ν)) =
        (ENNReal.ofReal (∫ y, (returnTime S y : ℝ) ∂ν))⁻¹ *
          ∫⁻ y, ENNReal.ofReal (returnSum g y) ∂ν := by
      simp only [towerLift, lintegral_smul_measure, smul_eq_mul]
      change (ENNReal.ofReal (∫ y, (returnTime S y : ℝ) ∂ν))⁻¹ *
          ∫⁻ x, (ENNReal.ofReal ∘ g) x ∂(ν.bind (@towerKernel S)) = _
      rw [Measure.lintegral_bind (measurable_towerKernel S).aemeasurable
        (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable]
      congr 1
      refine lintegral_congr fun y => ?_
      have htk_int : (∫⁻ x, (ENNReal.ofReal ∘ g) x ∂towerKernel y) =
          ∑ j ∈ Finset.range (returnTime S y),
            ENNReal.ofReal (g ((sGapShift S)^[j] (renewalEncode S y))) := by
        dsimp [towerKernel]
        induction Finset.range (returnTime S y) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure]
          congr 1
          exact lintegral_dirac' _ (ENNReal.measurable_ofReal.comp hg_meas)
      rw [htk_int, returnSum_def, ENNReal.ofReal_sum_of_nonneg fun j _ => hg0 _]
    rw [hbind, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hm_pos.le]
  let fPos : SGapSpace S → ℝ := fun x => max (f x) 0
  let fNeg : SGapSpace S → ℝ := fun x => max (-f x) 0
  have hfPos_meas : Measurable fPos := hf_meas.max measurable_const
  have hfNeg_meas : Measurable fNeg := hf_meas.neg.max measurable_const
  have hfPos_int : Integrable fPos (towerLift ν) :=
    Integrable.of_bound hfPos_meas.aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (le_abs_self _) (hf_bdd x)) hM0)
  have hfNeg_int : Integrable fNeg (towerLift ν) :=
    Integrable.of_bound hfNeg_meas.aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (neg_le_abs _) (hf_bdd x)) hM0)
  have hFPos_int : Integrable (returnSum fPos) ν := by
    refine Integrable.mono' (hm.const_mul M) (hmeas_sum fPos hfPos_meas).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _),
      returnSum_def]
    calc
      ∑ j ∈ Finset.range (returnTime S y), fPos ((sGapShift S)^[j] (renewalEncode S y))
        ≤ ∑ _ ∈ Finset.range (returnTime S y), M :=
          Finset.sum_le_sum fun j _ => max_le (le_trans (le_abs_self _) (hf_bdd _)) hM0
      _ = M * (returnTime S y : ℝ) := by simp [mul_comm]
  have hFNeg_int : Integrable (returnSum fNeg) ν := by
    refine Integrable.mono' (hm.const_mul M) (hmeas_sum fNeg hfNeg_meas).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _),
      returnSum_def]
    calc
      ∑ j ∈ Finset.range (returnTime S y), fNeg ((sGapShift S)^[j] (renewalEncode S y))
        ≤ ∑ _ ∈ Finset.range (returnTime S y), M :=
          Finset.sum_le_sum fun j _ => max_le (le_trans (neg_le_abs _) (hf_bdd _)) hM0
      _ = M * (returnTime S y : ℝ) := by simp [mul_comm]
  have hmax : ∀ r : ℝ, max r 0 - max (-r) 0 = r := fun r => by
    rcases le_total 0 r with hr | hr
    · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), sub_zero]
    · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr), zero_sub, neg_neg]
  have hf_eq : f = fun x => fPos x - fNeg x := by
    ext x; exact (hmax (f x)).symm
  have hF_eq : returnSum f = fun y => returnSum fPos y - returnSum fNeg y := by
    ext y
    simp only [returnSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (hmax _).symm
  rw [hF_eq, integral_sub hFPos_int hFNeg_int]
  rw [hf_eq, integral_sub hfPos_int hfNeg_int]
  rw [h_nonneg fPos hfPos_meas (fun _ => le_max_right _ _)
        (fun x => max_le (le_trans (le_abs_self _) (hf_bdd x)) hM0),
      h_nonneg fNeg hfNeg_meas (fun _ => le_max_right _ _)
        (fun x => max_le (le_trans (neg_le_abs _) (hf_bdd x)) hM0)]
  ring

/-! ### Free energy defect -/

/-- The free energy defect $\Delta_\phi(\mu) = P - \bigl(h_\mu(\sigma) + \int \phi\,d\mu\bigr)$
on $X_S$. -/
@[expose] def freeEnergyDefect {S : Set ℕ} (P : ℝ) (ϕ : SGapSpace S → ℝ)
    (μ : Measure (SGapSpace S)) : ℝ :=
  P - ((MeasureTheory.kolmogorovSinaiEntropy (sGapShift S) μ).toReal + ∫ x, ϕ x ∂μ)

lemma freeEnergyDefect_def {S : Set ℕ} (P : ℝ) (ϕ : SGapSpace S → ℝ)
    (μ : Measure (SGapSpace S)) :
    freeEnergyDefect P ϕ μ =
      P - ((MeasureTheory.kolmogorovSinaiEntropy (sGapShift S) μ).toReal + ∫ x, ϕ x ∂μ) := rfl

end Papers.arxiv_2606_17031

end
