module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Full Shift Cylinders, Definability, and Minimal Periodic Extensions

Topological and symbolic-dynamical foundations for the full shift $X = \{0, 1\}^{\mathbb{Z}}$
(`ℤ → Bool`) and minimal periodic extensions in Alon Dogon and Thomas Vidick, *Polynomial
Hilbert-Schmidt stability of the lamplighter group*, `arXiv:2607.20135v1`.

## Main declarations

* `cantorShift`, `isTopologicalBasis_clopen_cantor`: right shift
  $(L x)_i = x_{i - 1}$, continuous `Multiplicative ℤ` action, and clopen basis of `ℤ → Bool`.
* `symmWindow`, `windowProj`, `windowRestrict`, `intervalProj`, `windowCyl`, `windowCylSet`:
  windows $F_n = [-n, n]$, projections $\pi_n$, and cylinders $\llbracket b \rrbracket$,
  $\llbracket B \rrbracket$.
* `IsWindowDefined`, `isClopen_iff_exists_isWindowDefined`:
  $n$-definability, Tychonoff clopenness, Boolean closure, shift complexity, and $\pi_n$ images.
* `periodicSet`, `aperiodicSet`, `IsClopenTower`, `towerSet`, `IsTowerDefined`,
  `IsDeltaClosedTower`, `IsWindowIndep`, `isWindowIndep_sub_one_iff_isClopenTower`: periodic sets
  and clopen towers.
* `approxAperiodicSet`, `approxPeriodicSet`, `approxAperiodicPatterns`, `approxPeriodicPatterns`:
  $\ell$-defined approximations $X_{\mathrm{aper}}^\ell(t)$, $X_{\mathrm{per}}^\ell(t)$,
  $Y_{\mathrm{aper}}^\ell(t)$, $Y_{\mathrm{per}}^\ell(t)$.
* `minPeriod`, `minPeriodicExt`, `extOrRestrict`:
  minimal period $\mathrm{per}(x)$, extension $\mathrm{ext}(x)$, and $x^\ell$, with maximal
  independence, overlap characterization, $F_{2t}$ recovery, shift equivariance, and nesting.

## Source correspondence

* `arXiv:2607.20135v1`, Section 2.1 (`\label{sec:Ber}`): `cantorShift`, `symmWindow`, `windowProj`,
  `windowCyl`, `windowCylSet`, `IsWindowDefined`, `isClopen_iff_exists_isWindowDefined`,
  `periodicSet`, `aperiodicSet`, `IsClopenTower`, `towerSet`, `IsTowerDefined`,
  `IsDeltaClosedTower`, `IsWindowIndep`, `isWindowIndep_sub_one_iff_isClopenTower`.
* `arXiv:2607.20135v1`, Section 6 (`\label{def:approx_per}`): `approxAperiodicSet`,
  `approxPeriodicSet`, `approxAperiodicPatterns`, `approxPeriodicPatterns`.
* `arXiv:2607.20135v1`, Section 6.1.1 (`\label{subsec:per}`, `\label{def:min_period}`,
  `\label{lem:per_ext_properties}`, `\label{rem:min_per}`): `minPeriod`, `minPeriodicExt`,
  `extOrRestrict`, `isGreatest_minPeriod_isWindowIndep`, `minPeriod_eq_sInf_intervalProj_eq`,
  `minPeriod_eq_and_eq_extOrRestrict_windowRestrict`, `minPeriod_extOrRestrict_of_le`,
  `extOrRestrict_extOrRestrict_of_le`, `minPeriod_windowProj_three_mul_zpow_minPeriodicExt`,
  `minPeriodicExt_windowProj_three_mul_zpow_minPeriodicExt`,
  `windowCyl_extOrRestrict_add_minPeriod_subset`, `mem_approxPeriodicPatterns_iff_minPeriod_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20135

open Function MeasureTheory Set TopologicalSpace

/-! ### 1. Full shift space, right shift homeomorphism, and `Multiplicative ℤ` action -/

/-- The Cantor full shift space `ℤ → Bool` is a Polish space under the product topology. -/
scoped instance instPolishSpaceCantor : PolishSpace (ℤ → Bool) :=
  have : SeparableSpace (ℤ → Bool) := inferInstance
  have : IsCompletelyMetrizableSpace (ℤ → Bool) := inferInstance
  inferInstance

/-- The right shift homeomorphism $(L x)_i = x_{i - 1}$ on the full shift space `ℤ → Bool`. -/
def cantorShift : (ℤ → Bool) ≃ₜ (ℤ → Bool) where
  toFun x i := x (i - 1)
  invFun x i := x (i + 1)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma cantorShift_def (x : ℤ → Bool) : cantorShift x = fun i ↦ x (i - 1) := rfl
@[simp, grind =] lemma cantorShift_apply (x : ℤ → Bool) (i : ℤ) : cantorShift x i = x (i - 1) := rfl
@[simp, grind =]
lemma cantorShift_symm_apply (x : ℤ → Bool) (i : ℤ) : cantorShift.symm x i = x (i + 1) := rfl
@[simp, grind =] lemma cantorShift_pow_apply (k : ℕ) (x : ℤ → Bool) (i : ℤ) :
    ((cantorShift ^ k) x) i = x (i - (k : ℤ)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih => rw [pow_succ', Homeomorph.mul_apply, cantorShift_apply, ih]; congr 1; omega
private lemma cantorShift_inv_pow_apply (k : ℕ) (x : ℤ → Bool) (i : ℤ) :
    ((cantorShift⁻¹ ^ k) x) i = x (i + (k : ℤ)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Homeomorph.mul_apply, Homeomorph.inv_apply, cantorShift_symm_apply, ih]
    congr 1; omega
@[simp, grind =] lemma cantorShift_zpow_apply (k : ℤ) (x : ℤ → Bool) (i : ℤ) :
    ((cantorShift ^ k) x) i = x (i - k) := by
  cases k with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, ← inv_pow, cantorShift_inv_pow_apply]; congr 1
@[fun_prop] lemma measurable_cantorShift : Measurable cantorShift :=
  cantorShift.continuous.measurable
@[fun_prop] lemma measurable_cantorShift_zpow (k : ℤ) : Measurable (cantorShift ^ k) :=
  (cantorShift ^ k).continuous.measurable

/-- Group action of `Multiplicative ℤ` on `ℤ → Bool` induced by `cantorShift`. -/
scoped instance instMulActionMultiplicativeInt : MulAction (Multiplicative ℤ) (ℤ → Bool) where
  smul g x := (cantorShift ^ g.toAdd) x
  one_smul x := by change (cantorShift ^ (0 : ℤ)) x = x; simp
  mul_smul g h x := by
    change (cantorShift ^ (g.toAdd + h.toAdd)) x =
      (cantorShift ^ g.toAdd) ((cantorShift ^ h.toAdd) x)
    rw [zpow_add, Homeomorph.mul_apply]
/-- Continuity of the `Multiplicative ℤ` shift action on `ℤ → Bool`. -/
scoped instance instContinuousConstSMulMultiplicativeInt :
    ContinuousConstSMul (Multiplicative ℤ) (ℤ → Bool) where
  continuous_const_smul g := (cantorShift ^ g.toAdd).continuous
@[scoped simp, scoped grind =] lemma smul_cantor_eq_zpow (g : Multiplicative ℤ) (x : ℤ → Bool) :
    g • x = (cantorShift ^ g.toAdd) x := rfl
lemma ofAdd_smul_cantor (k : ℤ) (x : ℤ → Bool) :
    Multiplicative.ofAdd k • x = (cantorShift ^ k) x := rfl
lemma smul_image_cantor (k : ℤ) (s : Set (ℤ → Bool)) :
    (Multiplicative.ofAdd k • ·) '' s = (cantorShift ^ k) '' s := rfl

/-- The clopen subsets form a topological basis for the Cantor shift space `ℤ → Bool`. -/
theorem isTopologicalBasis_clopen_cantor :
    IsTopologicalBasis {U : Set (ℤ → Bool) | IsClopen U} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.isOpen) fun x U hx hU ↦ ?_
  obtain ⟨I, _, hI_open, hI_sub⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨(I : Set ℤ).pi fun i ↦ {x i}, ⟨isClosed_set_pi fun _ _ ↦ isClosed_discrete _,
    isOpen_set_pi I.finite_toSet fun _ _ ↦ isOpen_discrete _⟩, fun _ _ ↦ rfl, ?_⟩
  exact fun y hy ↦ hI_sub fun i hi ↦ (hy i hi : y i = x i) ▸ (hI_open i hi).2

/-! ### 2. Symmetric windows, coordinate projections, and cylinder sets -/

/-- The symmetric integer window $F_n = [-n, n] \subset \mathbb{Z}$. -/
def symmWindow (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
lemma symmWindow_def (n : ℕ) : symmWindow n = Finset.Icc (-(n : ℤ)) (n : ℤ) := rfl
@[simp, grind =] lemma mem_symmWindow_iff {n : ℕ} {i : ℤ} :
    i ∈ symmWindow n ↔ -(n : ℤ) ≤ i ∧ i ≤ (n : ℤ) := Finset.mem_Icc
lemma mem_symmWindow_iff_natAbs_le {n : ℕ} {i : ℤ} : i ∈ symmWindow n ↔ i.natAbs ≤ n := by
  rw [mem_symmWindow_iff]; omega
lemma zero_mem_symmWindow (n : ℕ) : (0 : ℤ) ∈ symmWindow n := by simp
@[simp] lemma symmWindow_zero : symmWindow 0 = {0} := by simp [symmWindow]
@[simp, grind =] lemma card_symmWindow (n : ℕ) : (symmWindow n).card = 2 * n + 1 := by
  rw [symmWindow, Int.card_Icc]; omega
lemma card_pattern_symmWindow (n : ℕ) :
    Fintype.card (symmWindow n → Bool) = 2 ^ (2 * n + 1) := by simp
/-- Monotonicity of symmetric windows $F_m \subseteq F_n$ for $m \le n$. -/
theorem symmWindow_mono {m n : ℕ} (h : m ≤ n) : symmWindow m ⊆ symmWindow n := fun _ hi ↦ by
  rw [mem_symmWindow_iff] at hi ⊢; omega

/-- Projection $\pi_n : \{0, 1\}^{\mathbb{Z}} \to \{0, 1\}^{F_n}$ restricting to `symmWindow n`. -/
def windowProj (n : ℕ) (x : ℤ → Bool) : symmWindow n → Bool := fun i ↦ x i.1
lemma windowProj_def (n : ℕ) (x : ℤ → Bool) : windowProj n x = fun i ↦ x i.1 := rfl
@[simp, grind =]
lemma windowProj_apply (n : ℕ) (x : ℤ → Bool) (i : symmWindow n) : windowProj n x i = x i.1 := rfl
lemma windowProj_eq_iff {n : ℕ} {x y : ℤ → Bool} :
    windowProj n x = windowProj n y ↔ ∀ i ∈ symmWindow n, x i = y i :=
  ⟨fun h i hi ↦ congr_fun h ⟨i, hi⟩, fun h ↦ funext fun i ↦ h i.1 i.2⟩
@[fun_prop] lemma continuous_windowProj (n : ℕ) : Continuous (windowProj n) := by
  unfold windowProj; fun_prop
@[fun_prop] lemma measurable_windowProj (n : ℕ) : Measurable (windowProj n) :=
  (continuous_windowProj n).measurable
/-- The window projection $\pi_n$ is surjective. -/
theorem surjective_windowProj (n : ℕ) : Surjective (windowProj n) := fun b ↦
  ⟨fun i ↦ if hi : i ∈ symmWindow n then b ⟨i, hi⟩ else false,
    funext fun i ↦ dite_eq_left_of_eq_true (eq_true i.2)⟩

/-- Restriction of a finite pattern on $F_n$ to a smaller window $F_m$ ($m \le n$). -/
def windowRestrict {m n : ℕ} (h : m ≤ n) (b : symmWindow n → Bool) : symmWindow m → Bool :=
  fun i ↦ b ⟨i.1, symmWindow_mono h i.2⟩
lemma windowRestrict_def {m n : ℕ} (h : m ≤ n) (b : symmWindow n → Bool) :
    windowRestrict h b = fun i ↦ b ⟨i.1, symmWindow_mono h i.2⟩ := rfl
@[simp, grind =]
lemma windowRestrict_apply {m n : ℕ} (h : m ≤ n) (b : symmWindow n → Bool) (i : symmWindow m) :
    windowRestrict h b i = b ⟨i.1, symmWindow_mono h i.2⟩ := rfl
@[simp] lemma windowRestrict_windowProj {m n : ℕ} (h : m ≤ n) (x : ℤ → Bool) :
    windowRestrict h (windowProj n x) = windowProj m x := rfl

/-- Restriction of configurations `ℤ → Bool` to a closed integer interval `[a, b]`. -/
def intervalProj (a b : ℤ) (x : ℤ → Bool) : Finset.Icc a b → Bool := fun i ↦ x i.1
lemma intervalProj_def (a b : ℤ) (x : ℤ → Bool) : intervalProj a b x = fun i ↦ x i.1 := rfl
@[simp, grind =] lemma intervalProj_apply (a b : ℤ) (x : ℤ → Bool) (i : Finset.Icc a b) :
    intervalProj a b x i = x i.1 := rfl

/-- Cylinder set $\llbracket b \rrbracket = \pi_n^{-1}(\{b\})$ associated to a pattern on $F_n$. -/
def windowCyl {n : ℕ} (b : symmWindow n → Bool) : Set (ℤ → Bool) := windowProj n ⁻¹' {b}
lemma windowCyl_def {n : ℕ} (b : symmWindow n → Bool) : windowCyl b = windowProj n ⁻¹' {b} := rfl
@[simp, grind =] lemma mem_windowCyl_iff {n : ℕ} {b : symmWindow n → Bool} {x : ℤ → Bool} :
    x ∈ windowCyl b ↔ windowProj n x = b := Iff.rfl
lemma mem_windowCyl_iff_forall {n : ℕ} {b : symmWindow n → Bool} {x : ℤ → Bool} :
    x ∈ windowCyl b ↔ ∀ (i : ℤ) (hi : i ∈ symmWindow n), x i = b ⟨i, hi⟩ :=
  ⟨fun h i hi ↦ congr_fun h ⟨i, hi⟩, fun h ↦ funext fun i ↦ h i.1 i.2⟩

/-- Generalized cylinder set $\llbracket B \rrbracket = \pi_n^{-1}(B)$ for $B \subseteq 2^{F_n}$. -/
def windowCylSet {n : ℕ} (B : Set (symmWindow n → Bool)) : Set (ℤ → Bool) := windowProj n ⁻¹' B
lemma windowCylSet_def {n : ℕ} (B : Set (symmWindow n → Bool)) :
    windowCylSet B = windowProj n ⁻¹' B := rfl
@[simp, grind =]
lemma mem_windowCylSet_iff {n : ℕ} {B : Set (symmWindow n → Bool)} {x : ℤ → Bool} :
    x ∈ windowCylSet B ↔ windowProj n x ∈ B := Iff.rfl
@[simp] lemma windowCylSet_singleton {n : ℕ} (b : symmWindow n → Bool) :
    windowCylSet {b} = windowCyl b := rfl
lemma windowCylSet_eq_biUnion {n : ℕ} (B : Set (symmWindow n → Bool)) :
    windowCylSet B = ⋃ b ∈ B, windowCyl b := by ext x; simp
lemma nonempty_windowCyl {n : ℕ} (b : symmWindow n → Bool) : (windowCyl b).Nonempty :=
  let ⟨x, hx⟩ := surjective_windowProj n b; ⟨x, hx⟩
@[simp] lemma image_windowProj_windowCyl {n : ℕ} (b : symmWindow n → Bool) :
    windowProj n '' windowCyl b = {b} := (surjective_windowProj n).image_preimage {b}
@[simp] lemma image_windowProj_windowCylSet {n : ℕ} (B : Set (symmWindow n → Bool)) :
    windowProj n '' windowCylSet B = B := (surjective_windowProj n).image_preimage B
lemma image_windowProj_windowCyl_of_le {m n : ℕ} (h : m ≤ n) (b : symmWindow n → Bool) :
    windowProj m '' windowCyl b = {windowRestrict h b} := by
  ext y; refine ⟨by rintro ⟨x, hx, rfl⟩; rw [mem_windowCyl_iff] at hx; simp [← hx], ?_⟩
  rintro rfl; obtain ⟨x, hx⟩ := nonempty_windowCyl b
  exact ⟨x, hx, by rw [← windowRestrict_windowProj h x, hx]⟩
/-- Every generalized cylinder set $\llbracket B \rrbracket$ is clopen in `ℤ → Bool`. -/
theorem isClopen_windowCylSet {n : ℕ} (B : Set (symmWindow n → Bool)) :
    IsClopen (windowCylSet B) := (isClopen_discrete B).preimage (continuous_windowProj n)
/-- Every cylinder set $\llbracket b \rrbracket$ is clopen in `ℤ → Bool`. -/
theorem isClopen_windowCyl {n : ℕ} (b : symmWindow n → Bool) : IsClopen (windowCyl b) :=
  isClopen_windowCylSet {b}
lemma measurableSet_windowCylSet {n : ℕ} (B : Set (symmWindow n → Bool)) :
    MeasurableSet (windowCylSet B) := (isClopen_windowCylSet B).isOpen.measurableSet
lemma measurableSet_windowCyl {n : ℕ} (b : symmWindow n → Bool) : MeasurableSet (windowCyl b) :=
  (isClopen_windowCyl b).isOpen.measurableSet
lemma disjoint_windowCyl_of_ne {n : ℕ} {b₁ b₂ : symmWindow n → Bool} (h : b₁ ≠ b₂) :
    Disjoint (windowCyl b₁) (windowCyl b₂) :=
  disjoint_iff_inf_le.mpr fun _ ⟨h₁, h₂⟩ ↦ h (h₁.symm.trans h₂)
lemma pairwiseDisjoint_windowCyl (n : ℕ) (B : Set (symmWindow n → Bool)) :
    B.PairwiseDisjoint (windowCyl (n := n)) := fun _ _ _ _ hne ↦ disjoint_windowCyl_of_ne hne
/-- The cylinder sets over all patterns on $F_n$ partition `ℤ → Bool`. -/
theorem iUnion_windowCyl_eq_univ (n : ℕ) : (⋃ b : symmWindow n → Bool, windowCyl b) = univ := by
  ext x; simp

/-! ### 3. `n`-definability, Tychonoff clopen characterization, and shift complexity -/

/-- A subset $s \subseteq 2^{\mathbb{Z}}$ is *$n$-defined* if $s = \llbracket B \rrbracket$ for
some $B \subseteq 2^{F_n}$. -/
def IsWindowDefined (n : ℕ) (s : Set (ℤ → Bool)) : Prop :=
  ∃ B : Set (symmWindow n → Bool), s = windowCylSet B
lemma isWindowDefined_def (n : ℕ) (s : Set (ℤ → Bool)) :
    IsWindowDefined n s = (∃ B : Set (symmWindow n → Bool), s = windowCylSet B) := rfl
/-- Characterization of $n$-definability via saturation under $\pi_n$. -/
theorem isWindowDefined_iff_preimage_image {n : ℕ} {s : Set (ℤ → Bool)} :
    IsWindowDefined n s ↔ windowProj n ⁻¹' (windowProj n '' s) = s := by
  refine ⟨?_, fun h ↦ ⟨windowProj n '' s, h.symm⟩⟩
  rintro ⟨B, rfl⟩; rw [image_windowProj_windowCylSet, windowCylSet_def]
lemma IsWindowDefined.windowCylSet_image {n : ℕ} {s : Set (ℤ → Bool)}
    (hs : IsWindowDefined n s) : windowCylSet (windowProj n '' s) = s :=
  isWindowDefined_iff_preimage_image.mp hs
/-- Disjoint decomposition of an $n$-defined set into cylinder sets over its $\pi_n$-projection. -/
theorem IsWindowDefined.eq_biUnion_windowCyl {n : ℕ} {s : Set (ℤ → Bool)}
    (hs : IsWindowDefined n s) : s = ⋃ b ∈ windowProj n '' s, windowCyl b :=
  hs.windowCylSet_image.symm.trans (windowCylSet_eq_biUnion _)
/-- Coordinate-agreement characterization of $n$-definability. -/
theorem isWindowDefined_iff_agree {n : ℕ} {s : Set (ℤ → Bool)} :
    IsWindowDefined n s ↔
      ∀ x y : ℤ → Bool, (∀ i ∈ symmWindow n, x i = y i) → (x ∈ s ↔ y ∈ s) := by
  rw [isWindowDefined_iff_preimage_image]
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ Subset.antisymm
    (fun x ⟨y, hy, hyx⟩ ↦ (h y x (windowProj_eq_iff.mp hyx)).mp hy) (subset_preimage_image _ _)⟩
  rw [← h, mem_preimage, mem_preimage, windowProj_eq_iff.mpr hxy]

@[simp] lemma IsWindowDefined.empty (n : ℕ) : IsWindowDefined n ∅ := ⟨∅, rfl⟩
@[simp] lemma IsWindowDefined.univ (n : ℕ) : IsWindowDefined n univ := ⟨Set.univ, rfl⟩
@[simp] lemma isWindowDefined_windowCylSet {n : ℕ} (B : Set (symmWindow n → Bool)) :
    IsWindowDefined n (windowCylSet B) := ⟨B, rfl⟩
@[simp] lemma isWindowDefined_windowCyl {n : ℕ} (b : symmWindow n → Bool) :
    IsWindowDefined n (windowCyl b) := ⟨{b}, rfl⟩
lemma IsWindowDefined.mono {m n : ℕ} {s : Set (ℤ → Bool)} (h : m ≤ n)
    (hs : IsWindowDefined m s) : IsWindowDefined n s := by
  rw [isWindowDefined_iff_agree] at hs ⊢
  exact fun x y hxy ↦ hs x y fun i hi ↦ hxy i (symmWindow_mono h hi)
lemma IsWindowDefined.compl {n : ℕ} {s : Set (ℤ → Bool)} (hs : IsWindowDefined n s) :
    IsWindowDefined n sᶜ := let ⟨B, hB⟩ := hs; ⟨Bᶜ, hB ▸ rfl⟩
@[simp] lemma isWindowDefined_compl_iff {n : ℕ} {s : Set (ℤ → Bool)} :
    IsWindowDefined n sᶜ ↔ IsWindowDefined n s :=
  ⟨fun h ↦ compl_compl s ▸ h.compl, IsWindowDefined.compl⟩
lemma IsWindowDefined.union {n : ℕ} {s₁ s₂ : Set (ℤ → Bool)}
    (hs₁ : IsWindowDefined n s₁) (hs₂ : IsWindowDefined n s₂) : IsWindowDefined n (s₁ ∪ s₂) := by
  rcases hs₁ with ⟨B₁, rfl⟩; rcases hs₂ with ⟨B₂, rfl⟩; exact ⟨B₁ ∪ B₂, rfl⟩
lemma IsWindowDefined.inter {n : ℕ} {s₁ s₂ : Set (ℤ → Bool)}
    (hs₁ : IsWindowDefined n s₁) (hs₂ : IsWindowDefined n s₂) : IsWindowDefined n (s₁ ∩ s₂) := by
  rcases hs₁ with ⟨B₁, rfl⟩; rcases hs₂ with ⟨B₂, rfl⟩; exact ⟨B₁ ∩ B₂, rfl⟩
lemma IsWindowDefined.sdiff {n : ℕ} {s₁ s₂ : Set (ℤ → Bool)}
    (hs₁ : IsWindowDefined n s₁) (hs₂ : IsWindowDefined n s₂) : IsWindowDefined n (s₁ \ s₂) :=
  hs₁.inter hs₂.compl
lemma IsWindowDefined.iUnion {ι : Sort*} {n : ℕ} {f : ι → Set (ℤ → Bool)}
    (hf : ∀ i, IsWindowDefined n (f i)) : IsWindowDefined n (⋃ i, f i) := by
  rw [isWindowDefined_iff_agree]; exact fun x y hxy ↦ by
    simp only [mem_iUnion]; exact exists_congr fun i ↦ isWindowDefined_iff_agree.mp (hf i) x y hxy
lemma IsWindowDefined.biUnion {ι : Type*} {n : ℕ} {I : Set ι} {f : ι → Set (ℤ → Bool)}
    (hf : ∀ i ∈ I, IsWindowDefined n (f i)) : IsWindowDefined n (⋃ i ∈ I, f i) :=
  IsWindowDefined.iUnion fun i ↦ IsWindowDefined.iUnion fun hi ↦ hf i hi
lemma IsWindowDefined.biInter {ι : Type*} {n : ℕ} {I : Set ι} {f : ι → Set (ℤ → Bool)}
    (hf : ∀ i ∈ I, IsWindowDefined n (f i)) : IsWindowDefined n (⋂ i ∈ I, f i) := by
  rw [← compl_compl (⋂ i ∈ I, f i), compl_iInter₂]
  exact (IsWindowDefined.biUnion fun i hi ↦ (hf i hi).compl).compl
lemma IsWindowDefined.isClopen {n : ℕ} {s : Set (ℤ → Bool)} (hs : IsWindowDefined n s) :
    IsClopen s := let ⟨B, hB⟩ := hs; hB ▸ isClopen_windowCylSet B
lemma IsWindowDefined.measurableSet {n : ℕ} {s : Set (ℤ → Bool)} (hs : IsWindowDefined n s) :
    MeasurableSet s := hs.isClopen.isOpen.measurableSet

/-- Tychonoff clopen characterization: $s \subseteq 2^{\mathbb{Z}}$ is clopen iff $n$-defined for
some $n \in \mathbb{N}$. -/
theorem isClopen_iff_exists_isWindowDefined {s : Set (ℤ → Bool)} :
    IsClopen s ↔ ∃ n : ℕ, IsWindowDefined n s := by
  refine ⟨fun hs ↦ ?_, fun ⟨_, hn⟩ ↦ hn.isClopen⟩
  have hrad : ∀ x : s, ∃ r : ℕ, windowCyl (windowProj r x.1) ⊆ s := fun x ↦ by
    obtain ⟨I, _, hI_open, hI_sub⟩ := isOpen_pi_iff.mp hs.isOpen x.1 x.2
    refine ⟨I.sup Int.natAbs, fun y hy ↦ hI_sub fun k hk ↦ ?_⟩
    have hk_mem : k ∈ symmWindow (I.sup Int.natAbs) :=
      mem_symmWindow_iff_natAbs_le.mpr (Finset.le_sup (f := Int.natAbs) hk)
    have hyx : y k = x.1 k := congr_fun hy ⟨k, hk_mem⟩
    rw [hyx]; exact (hI_open k hk).2
  choose r hr using hrad
  obtain ⟨F, hF⟩ := hs.isClosed.isCompact.elim_finite_subcover
    (fun x : s ↦ windowCyl (windowProj (r x) x.1)) (fun _ ↦ (isClopen_windowCyl _).isOpen)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩
  rw [Subset.antisymm hF (iUnion₂_subset fun x _ ↦ hr x)]
  exact ⟨F.sup r, IsWindowDefined.biUnion fun x hx ↦
    (isWindowDefined_windowCyl _).mono (Finset.le_sup hx)⟩

/-- Preimage of a $k$-defined set under `cantorShift ^ q` is `(k + q.natAbs)`-defined. -/
theorem IsWindowDefined.preimage_cantorShift_zpow {k : ℕ} {s : Set (ℤ → Bool)}
    (hs : IsWindowDefined k s) (q : ℤ) :
    IsWindowDefined (k + q.natAbs) ((cantorShift ^ q) ⁻¹' s) := by
  rw [isWindowDefined_iff_agree] at hs ⊢
  exact fun x y hxy ↦ hs ((cantorShift ^ q) x) ((cantorShift ^ q) y) fun i hi ↦ by
    rw [cantorShift_zpow_apply, cantorShift_zpow_apply]
    exact hxy (i - q) (by rw [mem_symmWindow_iff] at hi ⊢; omega)
/-- Image of a $k$-defined set under `cantorShift ^ q` is `(k + q.natAbs)`-defined. -/
theorem IsWindowDefined.image_cantorShift_zpow {k : ℕ} {s : Set (ℤ → Bool)}
    (hs : IsWindowDefined k s) (q : ℤ) :
    IsWindowDefined (k + q.natAbs) ((cantorShift ^ q) '' s) := by
  have heq : (cantorShift ^ q) '' s = (cantorShift ^ (-q)) ⁻¹' s := by
    rw [zpow_neg]; exact (cantorShift ^ q).preimage_symm.symm ▸ rfl
  rw [heq, ← Int.natAbs_neg q]; exact hs.preimage_cantorShift_zpow (-q)
/-- Disjointness of $\pi_n$-images of disjoint sets when the first set is $n$-defined. -/
theorem IsWindowDefined.disjoint_image_windowProj {n : ℕ} {s₁ s₂ : Set (ℤ → Bool)}
    (hs₁ : IsWindowDefined n s₁) (hd : Disjoint s₁ s₂) :
    Disjoint (windowProj n '' s₁) (windowProj n '' s₂) := by
  rw [disjoint_iff_inf_le]; rintro _ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx⟩⟩
  exact disjoint_left.mp hd
    ((isWindowDefined_iff_agree.mp hs₁ x₂ x₁ (windowProj_eq_iff.mp hx)).mpr hx₁) hx₂
lemma pairwiseDisjoint_image_windowProj {ι : Type*} {n : ℕ} {I : Set ι}
    {f : ι → Set (ℤ → Bool)} (hf : ∀ i ∈ I, IsWindowDefined n (f i)) (hd : I.PairwiseDisjoint f) :
    I.PairwiseDisjoint (fun i ↦ windowProj n '' f i) :=
  fun i hi _ hj hij ↦ (hf i hi).disjoint_image_windowProj (hd hi hj hij)

/-! ### 4. Periodic sets, clopen towers, `n`-defined towers, and `F_j`-independence -/

/-- Set $X_{\mathrm{per}}(t)$ of points in `ℤ → Bool` of period at most $t$ under $\alpha$. -/
def periodicSet (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (t : ℕ) : Set (ℤ → Bool) :=
  {x | ∃ i ∈ (symmWindow t).erase 0, (α ^ i) x = x}
lemma periodicSet_def (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (t : ℕ) :
    periodicSet α t = {x | ∃ i ∈ (symmWindow t).erase 0, (α ^ i) x = x} := rfl
@[simp, grind =] lemma mem_periodicSet_iff {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {t : ℕ} {x : ℤ → Bool} :
    x ∈ periodicSet α t ↔ ∃ i ∈ (symmWindow t).erase 0, (α ^ i) x = x := Iff.rfl
lemma mem_periodicSet_iff_exists_nat {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {t : ℕ} {x : ℤ → Bool} :
    x ∈ periodicSet α t ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ t ∧ (α ^ (j : ℤ)) x = x := by
  rw [mem_periodicSet_iff]; constructor
  · rintro ⟨i, hi, hix⟩; rw [Finset.mem_erase, mem_symmWindow_iff] at hi
    refine ⟨i.natAbs, by omega, by omega, ?_⟩
    rcases le_or_gt 0 i with hnn | hneg
    · rwa [Int.natAbs_of_nonneg hnn]
    · rw [(by omega : (i.natAbs : ℤ) = -i), zpow_neg, Homeomorph.inv_apply]
      exact (α ^ i).symm_apply_eq.mpr hix.symm
  · rintro ⟨j, hj1, hjt, hjx⟩
    exact ⟨(j : ℤ), Finset.mem_erase.mpr ⟨by omega, mem_symmWindow_iff.mpr ⟨by omega, by omega⟩⟩,
      hjx⟩
/-- Equality $X_{\mathrm{per}}(t) = \{x \mid \exists j \in [1, t], \alpha^j(x) = x\}$. -/
theorem periodicSet_eq_setOf_nat (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (t : ℕ) :
    periodicSet α t = {x | ∃ j : ℕ, 1 ≤ j ∧ j ≤ t ∧ (α ^ (j : ℤ)) x = x} :=
  Set.ext fun _ ↦ mem_periodicSet_iff_exists_nat
@[simp] lemma periodicSet_zero (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) : periodicSet α 0 = ∅ := by
  ext x; simp
lemma periodicSet_mono {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    periodicSet α t₁ ⊆ periodicSet α t₂ := fun _ hx ↦
  let ⟨j, hj1, hjt, hjx⟩ := mem_periodicSet_iff_exists_nat.mp hx
  mem_periodicSet_iff_exists_nat.mpr ⟨j, hj1, hjt.trans h, hjx⟩
/-- The periodic set $X_{\mathrm{per}}(t)$ is closed in `ℤ → Bool`. -/
theorem isClosed_periodicSet (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (t : ℕ) :
    IsClosed (periodicSet α t) := by
  have heq : periodicSet α t = ⋃ i ∈ (symmWindow t).erase 0, {x | (α ^ i) x = x} := by ext x; simp
  exact heq ▸ ((symmWindow t).erase 0).finite_toSet.isClosed_biUnion fun i _ ↦
    isClosed_eq (α ^ i).continuous continuous_id

/-- Set $X_{\mathrm{aper}}(t) = X \setminus X_{\mathrm{per}}(t)$ of $F_t$-aperiodic points. -/
def aperiodicSet (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (t : ℕ) : Set (ℤ → Bool) := (periodicSet α t)ᶜ
lemma aperiodicSet_def (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (t : ℕ) :
    aperiodicSet α t = (periodicSet α t)ᶜ := rfl
@[simp, grind =] lemma mem_aperiodicSet_iff {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {t : ℕ} {x : ℤ → Bool} :
    x ∈ aperiodicSet α t ↔ x ∉ periodicSet α t := Iff.rfl
@[simp] lemma aperiodicSet_zero (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) : aperiodicSet α 0 = univ := by
  simp [aperiodicSet]
/-- The aperiodic set $X_{\mathrm{aper}}(t)$ is open in `ℤ → Bool`. -/
theorem isOpen_aperiodicSet (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (t : ℕ) :
    IsOpen (aperiodicSet α t) := (isClosed_periodicSet α t).isOpen_compl

/-- Predicate asserting that $b$ is clopen and its first $j$ iterates under $\alpha$ are pairwise
disjoint, forming a clopen tower of height $j$. -/
def IsClopenTower (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (b : Set (ℤ → Bool)) (j : ℕ) : Prop :=
  IsClopen b ∧ Pairwise fun i₁ i₂ : Fin j ↦ Disjoint ((α ^ (i₁.1 : ℤ)) '' b) ((α ^ (i₂.1 : ℤ)) '' b)
lemma isClopenTower_def (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (b : Set (ℤ → Bool)) (j : ℕ) :
    IsClopenTower α b j = (IsClopen b ∧
      Pairwise fun i₁ i₂ : Fin j ↦ Disjoint ((α ^ (i₁.1 : ℤ)) '' b) ((α ^ (i₂.1 : ℤ)) '' b)) := rfl

/-- Union $\mathrm{Tow}(b, j) = \bigcup_{i = 0}^{j - 1} \alpha^i(b)$ of levels of a tower. -/
def towerSet (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (b : Set (ℤ → Bool)) (j : ℕ) : Set (ℤ → Bool) :=
  ⋃ i : Fin j, (α ^ (i.1 : ℤ)) '' b
lemma towerSet_def (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (b : Set (ℤ → Bool)) (j : ℕ) :
    towerSet α b j = ⋃ i : Fin j, (α ^ (i.1 : ℤ)) '' b := rfl
@[simp, grind =] lemma mem_towerSet_iff {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {b : Set (ℤ → Bool)}
    {j : ℕ} {x : ℤ → Bool} : x ∈ towerSet α b j ↔ ∃ i : Fin j, x ∈ (α ^ (i.1 : ℤ)) '' b :=
  mem_iUnion
@[simp] lemma towerSet_zero (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (b : Set (ℤ → Bool)) :
    towerSet α b 0 = ∅ := by ext x; simp [towerSet]
/-- The tower union $\mathrm{Tow}(b, j)$ of a clopen base $b$ is clopen. -/
theorem isClopen_towerSet {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {b : Set (ℤ → Bool)} (hb : IsClopen b)
    (j : ℕ) : IsClopen (towerSet α b j) :=
  isClopen_iUnion_of_finite fun i ↦ by
    rw [← Homeomorph.preimage_symm]; exact hb.preimage (α ^ (i.1 : ℤ)).symm.continuous

/-- A tower with base $b$ and height $j$ is *$n$-defined* if every level $\alpha^i(b)$ ($i < j$)
is $n$-defined. -/
def IsTowerDefined (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (n : ℕ) (b : Set (ℤ → Bool)) (j : ℕ) : Prop :=
  ∀ i < j, IsWindowDefined n ((α ^ (i : ℤ)) '' b)
lemma isTowerDefined_def (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (n : ℕ) (b : Set (ℤ → Bool)) (j : ℕ) :
    IsTowerDefined α n b j = (∀ i < j, IsWindowDefined n ((α ^ (i : ℤ)) '' b)) := rfl
lemma IsTowerDefined.mono {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {m n : ℕ} {b : Set (ℤ → Bool)}
    {j : ℕ} (h : m ≤ n) (ht : IsTowerDefined α m b j) : IsTowerDefined α n b j :=
  fun i hi ↦ (ht i hi).mono h
lemma IsTowerDefined.isWindowDefined_towerSet {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {n : ℕ}
    {b : Set (ℤ → Bool)} {j : ℕ} (ht : IsTowerDefined α n b j) :
    IsWindowDefined n (towerSet α b j) := IsWindowDefined.iUnion fun i : Fin j ↦ ht i.1 i.2
lemma IsWindowDefined.isTowerDefined_cantorShift {k : ℕ} {b : Set (ℤ → Bool)}
    (hb : IsWindowDefined k b) (j : ℕ) : IsTowerDefined cantorShift (k + (j - 1)) b j :=
  fun i hi ↦ (hb.image_cantorShift_zpow (i : ℤ)).mono (by omega)

/-- A tower $(b, j)$ is *$\delta$-closed* under $\mu$ if
$\mu(\alpha^j(b) \cap b) \ge (1 - \delta) \mu(b)$. -/
def IsDeltaClosedTower (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (μ : Measure (ℤ → Bool)) (δ : ℝ)
    (b : Set (ℤ → Bool)) (j : ℕ) : Prop :=
  (1 - δ) * μ.real b ≤ μ.real (((α ^ (j : ℤ)) '' b) ∩ b)
lemma isDeltaClosedTower_def (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (μ : Measure (ℤ → Bool)) (δ : ℝ)
    (b : Set (ℤ → Bool)) (j : ℕ) :
    IsDeltaClosedTower α μ δ b j = ((1 - δ) * μ.real b ≤ μ.real (((α ^ (j : ℤ)) '' b) ∩ b)) := rfl
@[simp, grind =] lemma isDeltaClosedTower_iff {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)}
    {μ : Measure (ℤ → Bool)} {δ : ℝ} {b : Set (ℤ → Bool)} {j : ℕ} :
    IsDeltaClosedTower α μ δ b j ↔ (1 - δ) * μ.real b ≤ μ.real (((α ^ (j : ℤ)) '' b) ∩ b) := Iff.rfl

/-- A subset $b \subseteq 2^{\mathbb{Z}}$ is *$F_j$-independent* under $\alpha$ if
$b \cap \alpha^i(b) = \emptyset$ for all $i \in F_j \setminus \{0\}$. -/
def IsWindowIndep (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (j : ℕ) (b : Set (ℤ → Bool)) : Prop :=
  ∀ i ∈ (symmWindow j).erase 0, Disjoint b ((α ^ i) '' b)
lemma isWindowIndep_def (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (j : ℕ) (b : Set (ℤ → Bool)) :
    IsWindowIndep α j b = (∀ i ∈ (symmWindow j).erase 0, Disjoint b ((α ^ i) '' b)) := rfl
@[simp] lemma isWindowIndep_zero (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (b : Set (ℤ → Bool)) :
    IsWindowIndep α 0 b := by simp [IsWindowIndep]
lemma isWindowIndep_iff_nat {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {j : ℕ} {b : Set (ℤ → Bool)} :
    IsWindowIndep α j b ↔ ∀ k : ℕ, 1 ≤ k → k ≤ j → Disjoint b ((α ^ (k : ℤ)) '' b) := by
  rw [isWindowIndep_def]; constructor
  · exact fun h k hk1 hkj ↦ h (k : ℤ)
      (Finset.mem_erase.mpr ⟨by omega, mem_symmWindow_iff.mpr ⟨by omega, by omega⟩⟩)
  · intro h i hi; rw [Finset.mem_erase, mem_symmWindow_iff] at hi
    rcases lt_or_gt_of_ne hi.1 with hneg | hpos
    · have hd : Disjoint b ((α ^ (-i)) '' b) := by
        rw [(by omega : -i = (i.natAbs : ℤ))]; exact h i.natAbs (by omega) (by omega)
      rw [disjoint_left]; rintro _ hxb ⟨y, hyb, rfl⟩
      exact disjoint_left.mp hd hyb
        ⟨(α ^ i) y, hxb, by rw [zpow_neg, Homeomorph.inv_apply, Homeomorph.symm_apply_apply]⟩
    · rw [(by omega : i = (i.natAbs : ℤ))]; exact h i.natAbs (by omega) (by omega)
lemma IsWindowIndep.anti {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {j₁ j₂ : ℕ} {b : Set (ℤ → Bool)}
    (h : j₁ ≤ j₂) (hb : IsWindowIndep α j₂ b) : IsWindowIndep α j₁ b :=
  fun i hi ↦ hb i (Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hi).1, symmWindow_mono h (Finset.mem_erase.mp hi).2⟩)
lemma IsWindowIndep.subset {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {j : ℕ} {b₁ b₂ : Set (ℤ → Bool)}
    (h : b₁ ⊆ b₂) (hb : IsWindowIndep α j b₂) : IsWindowIndep α j b₁ :=
  fun i hi ↦ (hb i hi).mono h (image_mono h)
/-- For $j \ge 1$, a clopen set $b$ is $F_{j - 1}$-independent iff $b$ is the base of a clopen
tower of height $j$. -/
theorem isWindowIndep_sub_one_iff_isClopenTower {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)}
    {b : Set (ℤ → Bool)} {j : ℕ} (hj : 1 ≤ j) (hb : IsClopen b) :
    IsWindowIndep α (j - 1) b ↔ IsClopenTower α b j := by
  constructor
  · intro hind; refine ⟨hb, fun i₁ i₂ hne ↦ ?_⟩; dsimp only
    have hmem : (i₂.1 : ℤ) - (i₁.1 : ℤ) ∈ (symmWindow (j - 1)).erase 0 := by
      rw [Finset.mem_erase, mem_symmWindow_iff]
      exact ⟨fun h0 ↦ hne (Fin.ext (by omega)), by omega, by omega⟩
    have himg : (α ^ (i₂.1 : ℤ)) '' b =
        (α ^ (i₁.1 : ℤ)) '' ((α ^ ((i₂.1 : ℤ) - (i₁.1 : ℤ))) '' b) := by
      rw [← image_comp]; refine congr_arg (· '' b) ?_; funext x
      change (α ^ (i₂.1 : ℤ)) x = ((α ^ (i₁.1 : ℤ)) * (α ^ ((i₂.1 : ℤ) - (i₁.1 : ℤ)))) x
      rw [← zpow_add, add_sub_cancel]
    rw [himg]; exact (Set.disjoint_image_iff (α ^ (i₁.1 : ℤ)).injective).mpr (hind _ hmem)
  · intro ht; rw [isWindowIndep_iff_nat]; intro k hk1 hkj
    let i₀ : Fin j := ⟨0, hj⟩; let iₖ : Fin j := ⟨k, by omega⟩
    have hne : i₀ ≠ iₖ := fun h ↦ by have : (0 : ℕ) = k := congr_arg Fin.val h; omega
    have hd := ht.2 hne; dsimp only [i₀, iₖ] at hd
    have h1 : ((α ^ ((0 : ℕ) : ℤ)) '' b) = b := by ext x; simp
    rwa [h1] at hd

/-! ### 5. Approximately aperiodic and approximately periodic sets and patterns -/

/-- Set $X_{\mathrm{aper}}^\ell(t)$ of configurations whose $\ell$-cylinder is $F_t$-independent. -/
def approxAperiodicSet (ℓ t : ℕ) : Set (ℤ → Bool) :=
  {x | IsWindowIndep cantorShift t (windowCyl (windowProj ℓ x))}
lemma approxAperiodicSet_def (ℓ t : ℕ) :
    approxAperiodicSet ℓ t = {x | IsWindowIndep cantorShift t (windowCyl (windowProj ℓ x))} := rfl
@[simp, grind =] lemma mem_approxAperiodicSet_iff {ℓ t : ℕ} {x : ℤ → Bool} :
    x ∈ approxAperiodicSet ℓ t ↔ IsWindowIndep cantorShift t (windowCyl (windowProj ℓ x)) := Iff.rfl

/-- Set $X_{\mathrm{per}}^\ell(t) = X \setminus X_{\mathrm{aper}}^\ell(t)$. -/
def approxPeriodicSet (ℓ t : ℕ) : Set (ℤ → Bool) := (approxAperiodicSet ℓ t)ᶜ
lemma approxPeriodicSet_def (ℓ t : ℕ) : approxPeriodicSet ℓ t = (approxAperiodicSet ℓ t)ᶜ := rfl
@[simp, grind =] lemma mem_approxPeriodicSet_iff {ℓ t : ℕ} {x : ℤ → Bool} :
    x ∈ approxPeriodicSet ℓ t ↔ ¬ IsWindowIndep cantorShift t (windowCyl (windowProj ℓ x)) :=
  Iff.rfl
@[simp] lemma compl_approxAperiodicSet (ℓ t : ℕ) :
    (approxAperiodicSet ℓ t)ᶜ = approxPeriodicSet ℓ t := rfl
@[simp] lemma compl_approxPeriodicSet (ℓ t : ℕ) :
    (approxPeriodicSet ℓ t)ᶜ = approxAperiodicSet ℓ t := compl_compl _
/-- Projection $Y_{\mathrm{aper}}^\ell(t) = \pi_\ell(X_{\mathrm{aper}}^\ell(t))$ to $F_\ell$. -/
def approxAperiodicPatterns (ℓ t : ℕ) : Set (symmWindow ℓ → Bool) :=
  windowProj ℓ '' approxAperiodicSet ℓ t
lemma approxAperiodicPatterns_def (ℓ t : ℕ) :
    approxAperiodicPatterns ℓ t = windowProj ℓ '' approxAperiodicSet ℓ t := rfl
/-- Projection $Y_{\mathrm{per}}^\ell(t) = \pi_\ell(X_{\mathrm{per}}^\ell(t))$ to $F_\ell$. -/
def approxPeriodicPatterns (ℓ t : ℕ) : Set (symmWindow ℓ → Bool) :=
  windowProj ℓ '' approxPeriodicSet ℓ t
lemma approxPeriodicPatterns_def (ℓ t : ℕ) :
    approxPeriodicPatterns ℓ t = windowProj ℓ '' approxPeriodicSet ℓ t := rfl
/-- The approximately aperiodic set $X_{\mathrm{aper}}^\ell(t)$ is $\ell$-defined. -/
theorem isWindowDefined_approxAperiodicSet (ℓ t : ℕ) :
    IsWindowDefined ℓ (approxAperiodicSet ℓ t) :=
  ⟨{y | IsWindowIndep cantorShift t (windowCyl y)}, rfl⟩
/-- The approximately periodic set $X_{\mathrm{per}}^\ell(t)$ is $\ell$-defined. -/
theorem isWindowDefined_approxPeriodicSet (ℓ t : ℕ) :
    IsWindowDefined ℓ (approxPeriodicSet ℓ t) := (isWindowDefined_approxAperiodicSet ℓ t).compl
lemma isClopen_approxAperiodicSet (ℓ t : ℕ) : IsClopen (approxAperiodicSet ℓ t) :=
  (isWindowDefined_approxAperiodicSet ℓ t).isClopen
lemma isClopen_approxPeriodicSet (ℓ t : ℕ) : IsClopen (approxPeriodicSet ℓ t) :=
  (isWindowDefined_approxPeriodicSet ℓ t).isClopen
@[simp, grind =] lemma mem_approxAperiodicPatterns_iff {ℓ t : ℕ} {y : symmWindow ℓ → Bool} :
    y ∈ approxAperiodicPatterns ℓ t ↔ IsWindowIndep cantorShift t (windowCyl y) :=
  ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hy ↦ by
    obtain ⟨x, rfl⟩ := surjective_windowProj ℓ y; exact ⟨x, hy, rfl⟩⟩
@[simp, grind =] lemma mem_approxPeriodicPatterns_iff {ℓ t : ℕ} {y : symmWindow ℓ → Bool} :
    y ∈ approxPeriodicPatterns ℓ t ↔ ¬ IsWindowIndep cantorShift t (windowCyl y) :=
  ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hy ↦ by
    obtain ⟨x, rfl⟩ := surjective_windowProj ℓ y; exact ⟨x, hy, rfl⟩⟩
@[simp] lemma compl_approxAperiodicPatterns (ℓ t : ℕ) :
    (approxAperiodicPatterns ℓ t)ᶜ = approxPeriodicPatterns ℓ t := by ext y; simp
@[simp] lemma compl_approxPeriodicPatterns (ℓ t : ℕ) :
    (approxPeriodicPatterns ℓ t)ᶜ = approxAperiodicPatterns ℓ t := by
  rw [← compl_approxAperiodicPatterns, compl_compl]
@[simp] lemma windowCylSet_approxAperiodicPatterns (ℓ t : ℕ) :
    windowCylSet (approxAperiodicPatterns ℓ t) = approxAperiodicSet ℓ t :=
  (isWindowDefined_approxAperiodicSet ℓ t).windowCylSet_image
@[simp] lemma windowCylSet_approxPeriodicPatterns (ℓ t : ℕ) :
    windowCylSet (approxPeriodicPatterns ℓ t) = approxPeriodicSet ℓ t :=
  (isWindowDefined_approxPeriodicSet ℓ t).windowCylSet_image
lemma biUnion_windowCyl_approxAperiodicPatterns (ℓ t : ℕ) :
    (⋃ y ∈ approxAperiodicPatterns ℓ t, windowCyl y) = approxAperiodicSet ℓ t :=
  ((isWindowDefined_approxAperiodicSet ℓ t).eq_biUnion_windowCyl).symm

/-! ### 6. Minimal period, minimal periodic extension, and extension/restriction API -/

private lemma periodic_add_mul {z : ℤ → Bool} {j : ℕ}
    (hper : (cantorShift ^ (j : ℤ)) z = z) (m q : ℤ) : z (m + (j : ℤ) * q) = z m := by
  have hq : ((cantorShift ^ (j : ℤ)) ^ q) z = z := by
    induction q using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add, zpow_one, Homeomorph.mul_apply, hper, ih]
    | pred k ih =>
      rw [zpow_sub, zpow_one, Homeomorph.mul_apply, Homeomorph.inv_apply,
        (cantorShift ^ (j : ℤ)).symm_apply_eq.mpr hper.symm, ih]
  rw [← zpow_mul] at hq; have := congr_fun hq (m + (j : ℤ) * q)
  rw [cantorShift_zpow_apply, add_sub_cancel_right] at this; exact this.symm

private lemma exists_periodic_mem_windowCyl_of_shift_agree {t : ℕ} (x : symmWindow t → Bool)
    {j : ℕ} (hj : 1 ≤ j)
    (hagree : ∀ (i : ℤ) (hi : i ∈ symmWindow t) (hij : i - (j : ℤ) ∈ symmWindow t),
      x ⟨i - j, hij⟩ = x ⟨i, hi⟩) :
    ∃ z ∈ windowCyl x, (cantorShift ^ (j : ℤ)) z = z := by
  have hstep : ∀ (a : ℤ) (q : ℕ) (ha : a ∈ symmWindow t)
      (hb : a + (q : ℤ) * (j : ℤ) ∈ symmWindow t),
      x ⟨a, ha⟩ = x ⟨a + (q : ℤ) * (j : ℤ), hb⟩ := by
    intro a q; induction q with
    | zero => intro ha _; congr 1; simp
    | succ q ih =>
      intro ha hb; have ha' := mem_symmWindow_iff.mp ha; have hb' := mem_symmWindow_iff.mp hb
      have hsub : (a + ((q + 1 : ℕ) : ℤ) * (j : ℤ)) - (j : ℤ) = a + (q : ℤ) * (j : ℤ) := by
        push_cast; ring
      have hmid : a + (q : ℤ) * (j : ℤ) ∈ symmWindow t :=
        mem_symmWindow_iff.mpr ⟨by nlinarith, by linarith⟩
      exact (ih ha hmid).trans ((Subtype.ext hsub :
        (⟨_, hsub ▸ hmid⟩ : symmWindow t) = ⟨_, hmid⟩) ▸ hagree _ hb (hsub ▸ hmid))
  let z : ℤ → Bool := fun n ↦
    if h : (n + (t : ℤ)) % (j : ℤ) ≤ 2 * (t : ℤ) then
      x ⟨(n + (t : ℤ)) % (j : ℤ) - (t : ℤ), mem_symmWindow_iff.mpr
        ⟨by have := Int.emod_nonneg (n + (t : ℤ)) (by omega : (j : ℤ) ≠ 0); omega, by omega⟩⟩
    else false
  refine ⟨z, mem_windowCyl_iff_forall.mpr fun i hi ↦ ?_, ?_⟩
  · have hi' := mem_symmWindow_iff.mp hi
    have hmod_nn : 0 ≤ (i + (t : ℤ)) % (j : ℤ) := Int.emod_nonneg _ (by omega)
    have hdiv_nn : 0 ≤ (i + (t : ℤ)) / (j : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    have hdiv_eq := Int.emod_add_mul_ediv (i + (t : ℤ)) (j : ℤ)
    have hmod_le : (i + (t : ℤ)) % (j : ℤ) ≤ 2 * (t : ℤ) := by nlinarith
    let a : ℤ := (i + (t : ℤ)) % (j : ℤ) - (t : ℤ); let q : ℕ := ((i + (t : ℤ)) / (j : ℤ)).toNat
    have hq_cast : (q : ℤ) = (i + (t : ℤ)) / (j : ℤ) := Int.toNat_of_nonneg hdiv_nn
    have ha_mem : a ∈ symmWindow t := mem_symmWindow_iff.mpr ⟨by omega, by omega⟩
    have hai : a + (q : ℤ) * (j : ℤ) = i := by dsimp [a]; rw [hq_cast]; nlinarith
    simp only [z, hmod_le, ↓reduceDIte]
    exact (hstep a q ha_mem (hai ▸ hi)).trans (congr_arg x (Subtype.ext hai))
  · ext n; rw [cantorShift_zpow_apply]
    have hmod : (n - (j : ℤ) + (t : ℤ)) % (j : ℤ) = (n + (t : ℤ)) % (j : ℤ) := by
      rw [(by ring : n - (j : ℤ) + (t : ℤ) = (n + (t : ℤ)) + (-1) * (j : ℤ)),
        Int.add_mul_emod_self_right]
    dsimp [z]; simp only [hmod]

private lemma mem_image_periodicSet_two_mul_add_one {t : ℕ} (x : symmWindow t → Bool) :
    x ∈ windowProj t '' periodicSet cantorShift (2 * t + 1) := by
  obtain ⟨z, hz_cyl, hz_per⟩ := exists_periodic_mem_windowCyl_of_shift_agree x (j := 2 * t + 1)
    (by omega) fun _ hi hij ↦ by rw [mem_symmWindow_iff] at hi hij; omega
  exact ⟨z, mem_periodicSet_iff_exists_nat.mpr ⟨2 * t + 1, by omega, le_rfl, hz_per⟩, hz_cyl⟩

/-- Minimal period $\mathrm{per}(x) = \min\{j \mid x \in \pi_t(X_{\mathrm{per}}(j))\}$. -/
noncomputable def minPeriod {t : ℕ} (x : symmWindow t → Bool) : ℕ :=
  sInf {j : ℕ | x ∈ windowProj t '' periodicSet cantorShift j}
lemma minPeriod_def {t : ℕ} (x : symmWindow t → Bool) :
    minPeriod x = sInf {j : ℕ | x ∈ windowProj t '' periodicSet cantorShift j} := rfl
lemma mem_image_periodicSet_minPeriod {t : ℕ} (x : symmWindow t → Bool) :
    x ∈ windowProj t '' periodicSet cantorShift (minPeriod x) :=
  Nat.sInf_mem (s := {j : ℕ | x ∈ windowProj t '' periodicSet cantorShift j})
    ⟨2 * t + 1, mem_image_periodicSet_two_mul_add_one x⟩
lemma minPeriod_le_iff_mem_image_periodicSet {t : ℕ} {x : symmWindow t → Bool} {j : ℕ} :
    minPeriod x ≤ j ↔ x ∈ windowProj t '' periodicSet cantorShift j :=
  ⟨fun h ↦ image_mono (periodicSet_mono h) (mem_image_periodicSet_minPeriod x),
    fun h ↦ Nat.sInf_le h⟩
/-- The minimal period of any pattern on $F_t$ satisfies $1 \le \mathrm{per}(x)$. -/
theorem one_le_minPeriod {t : ℕ} (x : symmWindow t → Bool) : 1 ≤ minPeriod x := by
  by_contra hlt
  have hmem := minPeriod_le_iff_mem_image_periodicSet.mp (by omega : minPeriod x ≤ 0); simp at hmem
/-- The minimal period of any pattern on $F_t$ satisfies $\mathrm{per}(x) \le 2t + 1$. -/
theorem minPeriod_le {t : ℕ} (x : symmWindow t → Bool) : minPeriod x ≤ 2 * t + 1 :=
  minPeriod_le_iff_mem_image_periodicSet.mpr (mem_image_periodicSet_two_mul_add_one x)
lemma minPeriod_le_of_periodic_mem_windowCyl {t : ℕ} {x : symmWindow t → Bool} {j : ℕ}
    (hj : 1 ≤ j) {z : ℤ → Bool} (hz : z ∈ windowCyl x)
    (hper : (cantorShift ^ (j : ℤ)) z = z) : minPeriod x ≤ j :=
  minPeriod_le_iff_mem_image_periodicSet.mpr
    ⟨z, mem_periodicSet_iff_exists_nat.mpr ⟨j, hj, le_rfl, hper⟩, hz⟩
lemma exists_periodic_mem_windowCyl_minPeriod {t : ℕ} (x : symmWindow t → Bool) :
    ∃ z ∈ windowCyl x, (cantorShift ^ (minPeriod x : ℤ)) z = z := by
  obtain ⟨z, hz_per, hz_cyl⟩ := mem_image_periodicSet_minPeriod x
  obtain ⟨k, hk1, hkle, hk_per⟩ := mem_periodicSet_iff_exists_nat.mp hz_per
  exact ⟨z, hz_cyl,
    le_antisymm hkle (minPeriod_le_of_periodic_mem_windowCyl hk1 hz_cyl hk_per) ▸ hk_per⟩
lemma minPeriod_eq_sInf_zpow {t : ℕ} (x : symmWindow t → Bool) :
    minPeriod x = sInf {j : ℕ | 1 ≤ j ∧ ∃ z ∈ windowCyl x, (cantorShift ^ (j : ℤ)) z = z} := by
  refine le_antisymm (le_csInf ⟨minPeriod x, one_le_minPeriod x,
      exists_periodic_mem_windowCyl_minPeriod x⟩ ?_)
    (Nat.sInf_le ⟨one_le_minPeriod x, exists_periodic_mem_windowCyl_minPeriod x⟩)
  rintro j ⟨hj1, z, hz, hper⟩; exact minPeriod_le_of_periodic_mem_windowCyl hj1 hz hper

/-- For $1 \le j \le 2t + 1$, any $j$-periodic element of $\llbracket x \rrbracket$ is unique. -/
theorem existsUnique_periodic_mem_windowCyl {t : ℕ} (x : symmWindow t → Bool) {j : ℕ}
    (hj1 : 1 ≤ j) (hjt : j ≤ 2 * t + 1) (hex : ∃ z ∈ windowCyl x, (cantorShift ^ (j : ℤ)) z = z) :
    ∃! z : ℤ → Bool, z ∈ windowCyl x ∧ (cantorShift ^ (j : ℤ)) z = z := by
  obtain ⟨z₀, hz₀, hper₀⟩ := hex; refine ⟨z₀, ⟨hz₀, hper₀⟩, fun z ⟨hz, hper⟩ ↦ ?_⟩; ext n
  let r : ℤ := (n + (t : ℤ)) % (j : ℤ) - (t : ℤ); let q : ℤ := (n + (t : ℤ)) / (j : ℤ)
  have hr_nn : 0 ≤ (n + (t : ℤ)) % (j : ℤ) := Int.emod_nonneg _ (by omega)
  have hr_lt : (n + (t : ℤ)) % (j : ℤ) < (j : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hr_mem : r ∈ symmWindow t := mem_symmWindow_iff.mpr ⟨by omega, by omega⟩
  have hdecomp : n = r + (j : ℤ) * q := by
    have := Int.emod_add_mul_ediv (n + (t : ℤ)) (j : ℤ); dsimp [r, q]; linarith
  rw [hdecomp, periodic_add_mul hper r q, periodic_add_mul hper₀ r q,
    mem_windowCyl_iff_forall.mp hz r hr_mem, mem_windowCyl_iff_forall.mp hz₀ r hr_mem]
/-- Singleton property of $\llbracket x \rrbracket \cap X_{\mathrm{per}}(\mathrm{per}(x))$. -/
theorem existsUnique_mem_windowCyl_inter_periodicSet {t : ℕ} (x : symmWindow t → Bool) :
    ∃! z : ℤ → Bool, z ∈ windowCyl x ∩ periodicSet cantorShift (minPeriod x) := by
  obtain ⟨z₀, ⟨hz₀_cyl, hz₀_per⟩, huniq⟩ := existsUnique_periodic_mem_windowCyl x
    (one_le_minPeriod x) (minPeriod_le x) (exists_periodic_mem_windowCyl_minPeriod x)
  refine ⟨z₀, ⟨hz₀_cyl, mem_periodicSet_iff_exists_nat.mpr
    ⟨minPeriod x, one_le_minPeriod x, le_rfl, hz₀_per⟩⟩, fun z ⟨hz_cyl, hz_per⟩ ↦ ?_⟩
  obtain ⟨k, hk1, hkle, hk_per⟩ := mem_periodicSet_iff_exists_nat.mp hz_per
  exact huniq z ⟨hz_cyl,
    le_antisymm hkle (minPeriod_le_of_periodic_mem_windowCyl hk1 hz_cyl hk_per) ▸ hk_per⟩

/-- Minimal periodic extension $\mathrm{ext}(x) \in 2^{\mathbb{Z}}$ of $x \in 2^{F_t}$. -/
noncomputable def minPeriodicExt {t : ℕ} (x : symmWindow t → Bool) : ℤ → Bool :=
  (existsUnique_mem_windowCyl_inter_periodicSet x).choose
lemma minPeriodicExt_def {t : ℕ} (x : symmWindow t → Bool) :
    minPeriodicExt x = (existsUnique_mem_windowCyl_inter_periodicSet x).choose := rfl
@[simp, grind =] lemma windowProj_minPeriodicExt {t : ℕ} (x : symmWindow t → Bool) :
    windowProj t (minPeriodicExt x) = x :=
  (existsUnique_mem_windowCyl_inter_periodicSet x).choose_spec.1.1
lemma minPeriodicExt_apply_of_mem {t : ℕ} (x : symmWindow t → Bool) {i : ℤ}
    (hi : i ∈ symmWindow t) : minPeriodicExt x i = x ⟨i, hi⟩ :=
  mem_windowCyl_iff_forall.mp (windowProj_minPeriodicExt x) i hi
lemma minPeriodicExt_mem_windowCyl {t : ℕ} (x : symmWindow t → Bool) :
    minPeriodicExt x ∈ windowCyl x := windowProj_minPeriodicExt x
lemma minPeriodicExt_mem_periodicSet {t : ℕ} (x : symmWindow t → Bool) :
    minPeriodicExt x ∈ periodicSet cantorShift (minPeriod x) :=
  (existsUnique_mem_windowCyl_inter_periodicSet x).choose_spec.1.2
lemma eq_minPeriodicExt_of_periodic_mem_windowCyl {t : ℕ} {x : symmWindow t → Bool}
    {z : ℤ → Bool} (hz : z ∈ windowCyl x)
    (hper : (cantorShift ^ (minPeriod x : ℤ)) z = z) : z = minPeriodicExt x :=
  (existsUnique_mem_windowCyl_inter_periodicSet x).choose_spec.2 z
    ⟨hz, mem_periodicSet_iff_exists_nat.mpr ⟨minPeriod x, one_le_minPeriod x, le_rfl, hper⟩⟩
/-- Periodicity $L^{\mathrm{per}(x)} \mathrm{ext}(x) = \mathrm{ext}(x)$ of `minPeriodicExt`
(integer-power form). -/
@[grind =] theorem cantorShift_minPeriod_minPeriodicExt {t : ℕ} (x : symmWindow t → Bool) :
    (cantorShift ^ (minPeriod x : ℤ)) (minPeriodicExt x) = minPeriodicExt x := by
  obtain ⟨z, hz, hper⟩ := exists_periodic_mem_windowCyl_minPeriod x
  rwa [← eq_minPeriodicExt_of_periodic_mem_windowCyl hz hper]

/-- Periodicity $L^{\mathrm{per}(x)} \mathrm{ext}(x) = \mathrm{ext}(x)$ of `minPeriodicExt`
(natural-power `simp` normal form). -/
@[simp] theorem cantorShift_pow_minPeriod_minPeriodicExt {t : ℕ} (x : symmWindow t → Bool) :
    (cantorShift ^ minPeriod x) (minPeriodicExt x) = minPeriodicExt x := by
  simpa only [zpow_natCast] using cantorShift_minPeriod_minPeriodicExt x

/-- Extension or restriction $x^\ell \in 2^{F_\ell}$ of $x \in 2^{F_t}$: restriction to $F_\ell$
when $\ell \le t$, and $\pi_\ell(\mathrm{ext}(x))$ when $t < \ell$. -/
noncomputable def extOrRestrict {t : ℕ} (x : symmWindow t → Bool) (ℓ : ℕ) : symmWindow ℓ → Bool :=
  if h : ℓ ≤ t then windowRestrict h x else windowProj ℓ (minPeriodicExt x)
lemma extOrRestrict_def {t : ℕ} (x : symmWindow t → Bool) (ℓ : ℕ) :
    extOrRestrict x ℓ =
      if h : ℓ ≤ t then windowRestrict h x else windowProj ℓ (minPeriodicExt x) := rfl
lemma extOrRestrict_of_le {t ℓ : ℕ} (x : symmWindow t → Bool) (h : ℓ ≤ t) :
    extOrRestrict x ℓ = windowRestrict h x := by simp [extOrRestrict, h]
lemma extOrRestrict_of_lt {t ℓ : ℕ} (x : symmWindow t → Bool) (h : t < ℓ) :
    extOrRestrict x ℓ = windowProj ℓ (minPeriodicExt x) := by simp [extOrRestrict, not_le.mpr h]
/-- Unified identity $x^\ell = \pi_\ell(\mathrm{ext}(x))$ for all $\ell \in \mathbb{N}$. -/
theorem extOrRestrict_eq_windowProj_minPeriodicExt {t : ℕ} (x : symmWindow t → Bool) (ℓ : ℕ) :
    extOrRestrict x ℓ = windowProj ℓ (minPeriodicExt x) := by
  rcases le_or_gt ℓ t with h | h
  · rw [extOrRestrict_of_le x h]; nth_rw 1 [← windowProj_minPeriodicExt x]
    exact windowRestrict_windowProj h (minPeriodicExt x)
  · exact extOrRestrict_of_lt x h
lemma extOrRestrict_apply {t : ℕ} (x : symmWindow t → Bool) (ℓ : ℕ) (i : symmWindow ℓ) :
    extOrRestrict x ℓ i = minPeriodicExt x i.1 := by
  rw [extOrRestrict_eq_windowProj_minPeriodicExt, windowProj_apply]
@[simp, grind =] lemma extOrRestrict_self {t : ℕ} (x : symmWindow t → Bool) :
    extOrRestrict x t = x := by
  rw [extOrRestrict_eq_windowProj_minPeriodicExt, windowProj_minPeriodicExt]
lemma minPeriodicExt_mem_windowCyl_extOrRestrict {t : ℕ} (x : symmWindow t → Bool) (ℓ : ℕ) :
    minPeriodicExt x ∈ windowCyl (extOrRestrict x ℓ) :=
  (extOrRestrict_eq_windowProj_minPeriodicExt x ℓ).symm
lemma windowCyl_extOrRestrict_anti {t ℓ₁ ℓ₂ : ℕ} (x : symmWindow t → Bool) (h : ℓ₁ ≤ ℓ₂) :
    windowCyl (extOrRestrict x ℓ₂) ⊆ windowCyl (extOrRestrict x ℓ₁) := fun z hz ↦ by
  rw [mem_windowCyl_iff, extOrRestrict_eq_windowProj_minPeriodicExt, windowProj_eq_iff] at hz ⊢
  exact fun i hi ↦ hz i (symmWindow_mono h hi)
lemma image_windowProj_windowCyl_extOrRestrict {t ℓ : ℕ} (x : symmWindow t → Bool)
    (h : t ≤ ℓ) : windowProj t '' windowCyl (extOrRestrict x ℓ) = {x} := by
  rw [image_windowProj_windowCyl_of_le h, extOrRestrict_eq_windowProj_minPeriodicExt,
    windowRestrict_windowProj, windowProj_minPeriodicExt]

lemma exists_periodic_mem_windowCyl_iff_shift_agree {t : ℕ} (x : symmWindow t → Bool)
    {j : ℕ} (hj : 1 ≤ j) :
    (∃ z ∈ windowCyl x, (cantorShift ^ (j : ℤ)) z = z) ↔
      ∀ (i : ℤ) (hi : i ∈ symmWindow t) (hij : i - (j : ℤ) ∈ symmWindow t),
        x ⟨i - j, hij⟩ = x ⟨i, hi⟩ := by
  refine ⟨fun ⟨z, hz, hper⟩ i hi hij ↦ ?_, exists_periodic_mem_windowCyl_of_shift_agree x hj⟩
  have h3 := congr_fun hper i; rw [cantorShift_zpow_apply] at h3
  exact (mem_windowCyl_iff_forall.mp hz _ hij).symm.trans
    (h3.trans (mem_windowCyl_iff_forall.mp hz i hi))

private lemma not_disjoint_shift_windowCyl_iff_exists_periodic {t : ℕ} (x : symmWindow t → Bool)
    {j : ℕ} (hj : 1 ≤ j) :
    ¬ Disjoint (windowCyl x) ((cantorShift ^ (j : ℤ)) '' windowCyl x) ↔
      ∃ z ∈ windowCyl x, (cantorShift ^ (j : ℤ)) z = z := by
  rw [exists_periodic_mem_windowCyl_iff_shift_agree x hj, not_disjoint_iff]; constructor
  · rintro ⟨_, hz, w, hw, rfl⟩ i hi hij
    have h1 := mem_windowCyl_iff_forall.mp hz i hi; rw [cantorShift_zpow_apply] at h1
    exact (mem_windowCyl_iff_forall.mp hw _ hij).symm.trans h1
  · intro hagree
    obtain ⟨z, hz, hper⟩ := (exists_periodic_mem_windowCyl_iff_shift_agree x hj).mpr hagree
    exact ⟨z, hz, z, hz, hper⟩

lemma isWindowIndep_windowCyl_iff_lt_minPeriod {t m : ℕ} (x : symmWindow t → Bool) :
    IsWindowIndep cantorShift m (windowCyl x) ↔ m < minPeriod x := by
  rw [isWindowIndep_iff_nat]; constructor
  · intro h; by_contra hle
    obtain ⟨z, hz, hper⟩ := exists_periodic_mem_windowCyl_minPeriod x
    exact disjoint_left.mp (h (minPeriod x) (one_le_minPeriod x) (by omega)) hz ⟨z, hz, hper⟩
  · intro hlt k hk1 hkm; by_contra hnd
    obtain ⟨z, hz, hper⟩ := (not_disjoint_shift_windowCyl_iff_exists_periodic x hk1).mp hnd
    have := minPeriod_le_of_periodic_mem_windowCyl hk1 hz hper; omega
lemma isWindowIndep_sub_one_windowCyl_iff {t j : ℕ} (x : symmWindow t → Bool) (hj : 1 ≤ j) :
    IsWindowIndep cantorShift (j - 1) (windowCyl x) ↔ j ≤ minPeriod x := by
  rw [isWindowIndep_windowCyl_iff_lt_minPeriod, Nat.sub_lt_iff_lt_add hj, Nat.lt_succ_iff]
/-- Maximal independence: $\mathrm{per}(x)$ is the greatest $j \ge 1$ such that
$\llbracket x \rrbracket$ is $F_{j - 1}$-independent. -/
theorem isGreatest_minPeriod_isWindowIndep {t : ℕ} (x : symmWindow t → Bool) :
    IsGreatest {j : ℕ | 1 ≤ j ∧ IsWindowIndep cantorShift (j - 1) (windowCyl x)} (minPeriod x) :=
  ⟨⟨one_le_minPeriod x, (isWindowIndep_sub_one_windowCyl_iff x (one_le_minPeriod x)).mpr le_rfl⟩,
    fun _ ⟨hj1, hj⟩ ↦ (isWindowIndep_sub_one_windowCyl_iff x hj1).mp hj⟩
lemma isWindowIndep_minPeriod_sub_one_windowCyl_extOrRestrict {r ℓ : ℕ}
    (x : symmWindow r → Bool) (h : r ≤ ℓ) :
    IsWindowIndep cantorShift (minPeriod x - 1) (windowCyl (extOrRestrict x ℓ)) := by
  have hind := (isWindowIndep_sub_one_windowCyl_iff x (one_le_minPeriod x)).mpr le_rfl
  have hsub := windowCyl_extOrRestrict_anti x h; rw [extOrRestrict_self] at hsub
  exact hind.subset hsub

lemma intervalProj_image_shift_windowCyl_eq_iff {t : ℕ} (x : symmWindow t → Bool)
    {j : ℕ} (hj : 1 ≤ j) :
    intervalProj (-(t : ℤ) + (j : ℤ)) (t : ℤ) '' ((cantorShift ^ (j : ℤ)) '' windowCyl x) =
        intervalProj (-(t : ℤ) + (j : ℤ)) (t : ℤ) '' windowCyl x ↔
      ∀ (i : ℤ) (hi : i ∈ symmWindow t) (hij : i - (j : ℤ) ∈ symmWindow t),
        x ⟨i - j, hij⟩ = x ⟨i, hi⟩ := by
  obtain ⟨z₀, hz₀⟩ := nonempty_windowCyl x; constructor
  · intro heq i hi hij
    have hi' := mem_symmWindow_iff.mp hi; have hij' := mem_symmWindow_iff.mp hij
    obtain ⟨w, hw, hw_eq⟩ : intervalProj (-(t : ℤ) + (j : ℤ)) (t : ℤ) ((cantorShift ^ (j : ℤ)) z₀)
        ∈ intervalProj (-(t : ℤ) + (j : ℤ)) (t : ℤ) '' windowCyl x :=
      heq ▸ ⟨(cantorShift ^ (j : ℤ)) z₀, ⟨z₀, hz₀, rfl⟩, rfl⟩
    have hval := congr_fun hw_eq ⟨i, Finset.mem_Icc.mpr ⟨by omega, hi'.2⟩⟩
    simp only [intervalProj_apply, cantorShift_zpow_apply] at hval
    rw [← mem_windowCyl_iff_forall.mp hz₀ _ hij, ← hval, mem_windowCyl_iff_forall.mp hw i hi]
  · intro hagree
    have hshift (z : ℤ → Bool) (hz : z ∈ windowCyl x) :
        intervalProj (-(t : ℤ) + (j : ℤ)) (t : ℤ) ((cantorShift ^ (j : ℤ)) z) =
          intervalProj (-(t : ℤ) + (j : ℤ)) (t : ℤ) z₀ := funext fun i ↦ by
      have hi_cc := Finset.mem_Icc.mp i.2
      have hi_m : i.1 ∈ symmWindow t := mem_symmWindow_iff.mpr ⟨by omega, hi_cc.2⟩
      have hij_m : i.1 - (j : ℤ) ∈ symmWindow t := mem_symmWindow_iff.mpr ⟨by omega, by omega⟩
      simp only [intervalProj_apply, cantorShift_zpow_apply]
      rw [mem_windowCyl_iff_forall.mp hz₀ i.1 hi_m, mem_windowCyl_iff_forall.mp hz _ hij_m,
        hagree i.1 hi_m hij_m]
    refine Subset.antisymm (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z₀, hz₀, (hshift z hz).symm⟩)
      ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(cantorShift ^ (j : ℤ)) z₀, ⟨z₀, hz₀, rfl⟩, (hshift z₀ hz₀).trans (funext fun i ↦ ?_)⟩
    have hi_m : i.1 ∈ symmWindow t :=
      mem_symmWindow_iff.mpr ⟨by have := Finset.mem_Icc.mp i.2; omega, (Finset.mem_Icc.mp i.2).2⟩
    exact (mem_windowCyl_iff_forall.mp hz₀ i.1 hi_m).trans
      (mem_windowCyl_iff_forall.mp hz i.1 hi_m).symm

lemma isLeast_minPeriod_intervalProj_eq {t : ℕ} (x : symmWindow t → Bool) :
    IsLeast {j : ℕ | j ∈ Finset.Icc 1 (2 * t + 1) ∧
      intervalProj (-(t : ℤ) + (j : ℤ)) (t : ℤ) '' ((cantorShift ^ (j : ℤ)) '' windowCyl x) =
        intervalProj (-(t : ℤ) + (j : ℤ)) (t : ℤ) '' windowCyl x} (minPeriod x) := by
  refine ⟨⟨Finset.mem_Icc.mpr ⟨one_le_minPeriod x, minPeriod_le x⟩, ?_⟩, fun j ⟨hj_cc, hj_eq⟩ ↦ ?_⟩
  · rw [intervalProj_image_shift_windowCyl_eq_iff x (one_le_minPeriod x),
      ← exists_periodic_mem_windowCyl_iff_shift_agree x (one_le_minPeriod x)]
    exact exists_periodic_mem_windowCyl_minPeriod x
  · have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_cc).1
    obtain ⟨z, hz, hper⟩ := (exists_periodic_mem_windowCyl_iff_shift_agree x hj1).mpr
      ((intervalProj_image_shift_windowCyl_eq_iff x hj1).mp hj_eq)
    exact minPeriod_le_of_periodic_mem_windowCyl hj1 hz hper
/-- Overlap formula $\mathrm{per}(x) = \min\{j \in [1, 2t + 1] \mid
(L^j \llbracket x \rrbracket)|_{[-t + j, t]} = \llbracket x \rrbracket|_{[-t + j, t]}\}$. -/
theorem minPeriod_eq_sInf_intervalProj_eq {t : ℕ} (x : symmWindow t → Bool) :
    minPeriod x = sInf {j ∈ Finset.Icc 1 (2 * t + 1) |
      intervalProj (-(t : ℤ) + (j : ℤ)) (t : ℤ) '' ((cantorShift ^ (j : ℤ)) '' windowCyl x) =
        intervalProj (-(t : ℤ) + (j : ℤ)) (t : ℤ) '' windowCyl x} :=
  (isLeast_minPeriod_intervalProj_eq x).csInf_eq.symm
lemma minPeriod_eq_sInf_shift_agree {t : ℕ} (x : symmWindow t → Bool) :
    minPeriod x = sInf {j : ℕ | 1 ≤ j ∧ j ≤ 2 * t + 1 ∧
      ∀ (i : ℤ) (hi : i ∈ symmWindow t) (hij : i - (j : ℤ) ∈ symmWindow t),
        x ⟨i - j, hij⟩ = x ⟨i, hi⟩} := by
  rw [minPeriod_eq_sInf_intervalProj_eq]; congr 1; ext j; simp only [mem_ofPred_eq, Finset.mem_Icc]
  exact ⟨fun ⟨⟨h1, h2⟩, h⟩ ↦ ⟨h1, h2, (intervalProj_image_shift_windowCyl_eq_iff x h1).mp h⟩,
    fun ⟨h1, h2, h⟩ ↦ ⟨⟨h1, h2⟩, (intervalProj_image_shift_windowCyl_eq_iff x h1).mpr h⟩⟩

private lemma eq_of_periodic_agree_symmWindow {m p j : ℕ} {z₁ z₂ : ℤ → Bool}
    (hp1 : 1 ≤ p) (hpm : p ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hper₁ : (cantorShift ^ (p : ℤ)) z₁ = z₁) (hper₂ : (cantorShift ^ (j : ℤ)) z₂ = z₂)
    (hagree : ∀ i ∈ symmWindow m, z₁ i = z₂ i) : z₁ = z₂ := by
  have hz₂_p : (cantorShift ^ (p : ℤ)) z₂ = z₂ := by
    ext n; rw [cantorShift_zpow_apply]
    let b : ℤ := n % (j : ℤ); let q : ℤ := n / (j : ℤ)
    have hb_nn : 0 ≤ b := Int.emod_nonneg n (by omega)
    have hb_lt : b < (j : ℤ) := Int.emod_lt_of_pos n (by omega)
    have hn_eq : n = b + (j : ℤ) * q := (Int.emod_add_mul_ediv n (j : ℤ)).symm
    have hnp_eq : n - (p : ℤ) = (b - (p : ℤ)) + (j : ℤ) * q := by linarith
    have hb_mem : b ∈ symmWindow m := mem_symmWindow_iff.mpr ⟨by omega, by omega⟩
    have hbp_mem : b - (p : ℤ) ∈ symmWindow m := mem_symmWindow_iff.mpr ⟨by omega, by omega⟩
    have h1 := congr_fun hper₁ b; rw [cantorShift_zpow_apply] at h1
    rw [hnp_eq, periodic_add_mul hper₂ (b - (p : ℤ)) q, ← hagree _ hbp_mem, h1,
      hagree b hb_mem, ← periodic_add_mul hper₂ b q, ← hn_eq]
  obtain ⟨_, _, huniq⟩ := existsUnique_periodic_mem_windowCyl (windowProj m z₁)
    hp1 (by omega) ⟨z₁, rfl, hper₁⟩
  exact (huniq z₁ ⟨rfl, hper₁⟩).trans (huniq z₂ ⟨(windowProj_eq_iff.mpr hagree).symm, hz₂_p⟩).symm

lemma minPeriodicExt_extOrRestrict_of_le {m r : ℕ} {y : symmWindow r → Bool}
    (hy : minPeriod y ≤ m) : minPeriodicExt (extOrRestrict y m) = minPeriodicExt y := by
  let x := extOrRestrict y m
  have hx_mem : minPeriodicExt y ∈ windowCyl x := minPeriodicExt_mem_windowCyl_extOrRestrict y m
  have hp_le := minPeriod_le_of_periodic_mem_windowCyl (one_le_minPeriod y) hx_mem
    (cantorShift_minPeriod_minPeriodicExt y)
  exact eq_of_periodic_agree_symmWindow (one_le_minPeriod x) (hp_le.trans hy)
    (one_le_minPeriod y) hy (cantorShift_minPeriod_minPeriodicExt x)
    (cantorShift_minPeriod_minPeriodicExt y) fun i hi ↦
      (minPeriodicExt_apply_of_mem x hi).trans (mem_windowCyl_iff_forall.mp hx_mem i hi).symm
/-- Whenever $\mathrm{per}(y) \le m$, passing to $y^m \in 2^{F_m}$ preserves `minPeriod`. -/
theorem minPeriod_extOrRestrict_of_le {m r : ℕ} {y : symmWindow r → Bool} (hy : minPeriod y ≤ m) :
    minPeriod (extOrRestrict y m) = minPeriod y := by
  have hext := minPeriodicExt_extOrRestrict_of_le hy
  exact le_antisymm (minPeriod_le_of_periodic_mem_windowCyl (one_le_minPeriod y)
      (minPeriodicExt_mem_windowCyl_extOrRestrict y m) (cantorShift_minPeriod_minPeriodicExt y))
    (minPeriod_le_of_periodic_mem_windowCyl (one_le_minPeriod _) (minPeriodicExt_mem_windowCyl y)
      (hext ▸ cantorShift_minPeriod_minPeriodicExt (extOrRestrict y m)))
/-- Whenever $\mathrm{per}(y) \le m$, extending $y^m$ back to $F_r$ recovers $y$. -/
theorem extOrRestrict_extOrRestrict_of_le {m r : ℕ} {y : symmWindow r → Bool}
    (hy : minPeriod y ≤ m) : extOrRestrict (extOrRestrict y m) r = y := by
  rw [extOrRestrict_eq_windowProj_minPeriodicExt, minPeriodicExt_extOrRestrict_of_le hy,
    windowProj_minPeriodicExt]
/-- Restricting $y \in 2^{F_r}$ ($2t \le r$, $\mathrm{per}(y) \le t$) to $x = y|_{F_{2t}}$
preserves $\mathrm{per}$ and satisfies $y = x^r$. -/
theorem minPeriod_eq_and_eq_extOrRestrict_windowRestrict {t r : ℕ} (hr : 2 * t ≤ r)
    {y : symmWindow r → Bool} (hy : minPeriod y ≤ t) :
    minPeriod (windowRestrict hr y) = minPeriod y ∧ y = extOrRestrict (windowRestrict hr y) r := by
  rw [← extOrRestrict_of_le y hr]
  exact ⟨minPeriod_extOrRestrict_of_le (by omega),
    (extOrRestrict_extOrRestrict_of_le (by omega)).symm⟩
private lemma shift_minPeriodicExt_aux {r : ℕ} {x : symmWindow r → Bool} (hx : minPeriod x ≤ r)
    (k : ℤ) : minPeriodicExt (windowProj r ((cantorShift ^ k) (minPeriodicExt x))) =
      (cantorShift ^ k) (minPeriodicExt x) ∧
    minPeriod (windowProj r ((cantorShift ^ k) (minPeriodicExt x))) = minPeriod x := by
  let w := (cantorShift ^ k) (minPeriodicExt x); let y := windowProj r w
  have hw_per : (cantorShift ^ (minPeriod x : ℤ)) w = w := by
    dsimp [w]; rw [← Homeomorph.mul_apply, ← zpow_add, add_comm, zpow_add, Homeomorph.mul_apply,
      cantorShift_minPeriod_minPeriodicExt]
  have hy_le := minPeriod_le_of_periodic_mem_windowCyl (one_le_minPeriod x)
    (rfl : w ∈ windowCyl y) hw_per
  have hext : minPeriodicExt y = w := eq_of_periodic_agree_symmWindow (one_le_minPeriod y)
    (hy_le.trans hx) (one_le_minPeriod x) hx (cantorShift_minPeriod_minPeriodicExt y) hw_per
    fun i hi ↦ minPeriodicExt_apply_of_mem y hi
  have hw_yper : (cantorShift ^ (minPeriod y : ℤ)) w = w :=
    hext ▸ cantorShift_minPeriod_minPeriodicExt y
  have hinv : minPeriodicExt x = (cantorShift ^ (-k)) w := by
    dsimp [w]; rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Homeomorph.one_apply]
  have hx_yper : (cantorShift ^ (minPeriod y : ℤ)) (minPeriodicExt x) = minPeriodicExt x := by
    rw [hinv, ← Homeomorph.mul_apply, ← zpow_add, add_comm, zpow_add, Homeomorph.mul_apply, hw_yper]
  exact ⟨hext, le_antisymm hy_le (minPeriod_le_of_periodic_mem_windowCyl (one_le_minPeriod y)
    (minPeriodicExt_mem_windowCyl x) hx_yper)⟩
lemma minPeriodicExt_windowProj_zpow_minPeriodicExt {r : ℕ} {x : symmWindow r → Bool}
    (hx : minPeriod x ≤ r) (k : ℤ) :
    minPeriodicExt (windowProj r ((cantorShift ^ k) (minPeriodicExt x))) =
      (cantorShift ^ k) (minPeriodicExt x) := (shift_minPeriodicExt_aux hx k).1
lemma minPeriod_windowProj_zpow_minPeriodicExt {r : ℕ} {x : symmWindow r → Bool}
    (hx : minPeriod x ≤ r) (k : ℤ) :
    minPeriod (windowProj r ((cantorShift ^ k) (minPeriodicExt x))) = minPeriod x :=
  (shift_minPeriodicExt_aux hx k).2
/-- Shift invariance of `minPeriod` on $F_{3t}$ for patterns with $\mathrm{per}(x) \le t$. -/
theorem minPeriod_windowProj_three_mul_zpow_minPeriodicExt {t : ℕ}
    {x : symmWindow (3 * t) → Bool} (hx : minPeriod x ≤ t) (k : ℤ) :
    minPeriod (windowProj (3 * t) ((cantorShift ^ k) (minPeriodicExt x))) = minPeriod x :=
  minPeriod_windowProj_zpow_minPeriodicExt (by omega) k
/-- Shift equivariance of `minPeriodicExt` on $F_{3t}$ for patterns with $\mathrm{per}(x) \le t$. -/
theorem minPeriodicExt_windowProj_three_mul_zpow_minPeriodicExt {t : ℕ}
    {x : symmWindow (3 * t) → Bool} (hx : minPeriod x ≤ t) (k : ℤ) :
    minPeriodicExt (windowProj (3 * t) ((cantorShift ^ k) (minPeriodicExt x))) =
      (cantorShift ^ k) (minPeriodicExt x) :=
  minPeriodicExt_windowProj_zpow_minPeriodicExt (by omega) k
/-- Nesting $\llbracket x^{k + \mathrm{per}(x)} \rrbracket \subseteq
L^{\mathrm{per}(x)} \llbracket x^k \rrbracket \cap \llbracket x^k \rrbracket$. -/
theorem windowCyl_extOrRestrict_add_minPeriod_subset {r : ℕ} (x : symmWindow r → Bool) (k : ℕ) :
    windowCyl (extOrRestrict x (k + minPeriod x)) ⊆
      ((cantorShift ^ (minPeriod x : ℤ)) '' windowCyl (extOrRestrict x k)) ∩
        windowCyl (extOrRestrict x k) := by
  intro z hz; refine ⟨⟨(cantorShift ^ (-(minPeriod x : ℤ))) z, ?_, ?_⟩,
    windowCyl_extOrRestrict_anti x (Nat.le_add_right k (minPeriod x)) hz⟩
  · rw [mem_windowCyl_iff, extOrRestrict_eq_windowProj_minPeriodicExt, windowProj_eq_iff]
    intro i hi; rw [cantorShift_zpow_apply, sub_neg_eq_add]
    have hi_mem : i + (minPeriod x : ℤ) ∈ symmWindow (k + minPeriod x) := by
      rw [mem_symmWindow_iff] at hi ⊢; omega
    have hz_eq := mem_windowCyl_iff_forall.mp hz (i + (minPeriod x : ℤ)) hi_mem
    rw [extOrRestrict_apply] at hz_eq
    have he_eq := congr_fun (cantorShift_minPeriod_minPeriodicExt x) (i + (minPeriod x : ℤ))
    rw [cantorShift_zpow_apply, add_sub_cancel_right] at he_eq; exact hz_eq.trans he_eq.symm
  · rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]

/-- Identification $Y_{\mathrm{per}}^\ell(t) = \{y \in 2^{F_\ell} \mid \mathrm{per}(y) \le t\}$. -/
@[grind =] theorem mem_approxPeriodicPatterns_iff_minPeriod_le {ℓ t : ℕ}
    {y : symmWindow ℓ → Bool} : y ∈ approxPeriodicPatterns ℓ t ↔ minPeriod y ≤ t := by
  rw [mem_approxPeriodicPatterns_iff, isWindowIndep_windowCyl_iff_lt_minPeriod, not_lt]
lemma approxPeriodicPatterns_eq_setOf_minPeriod_le (ℓ t : ℕ) :
    approxPeriodicPatterns ℓ t = {y : symmWindow ℓ → Bool | minPeriod y ≤ t} :=
  Set.ext fun _ ↦ mem_approxPeriodicPatterns_iff_minPeriod_le
@[grind =] lemma mem_approxPeriodicSet_iff_minPeriod_le {ℓ t : ℕ} {z : ℤ → Bool} :
    z ∈ approxPeriodicSet ℓ t ↔ minPeriod (windowProj ℓ z) ≤ t := by
  rw [mem_approxPeriodicSet_iff, isWindowIndep_windowCyl_iff_lt_minPeriod, not_lt]
@[grind =] lemma mem_approxAperiodicPatterns_iff_lt_minPeriod {ℓ t : ℕ}
    {y : symmWindow ℓ → Bool} : y ∈ approxAperiodicPatterns ℓ t ↔ t < minPeriod y :=
  mem_approxAperiodicPatterns_iff.trans (isWindowIndep_windowCyl_iff_lt_minPeriod y)
@[grind =] lemma mem_approxAperiodicSet_iff_lt_minPeriod {ℓ t : ℕ} {z : ℤ → Bool} :
    z ∈ approxAperiodicSet ℓ t ↔ t < minPeriod (windowProj ℓ z) :=
  mem_approxAperiodicSet_iff.trans (isWindowIndep_windowCyl_iff_lt_minPeriod _)

end Papers.arxiv_2607_20135
