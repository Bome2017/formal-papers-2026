module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanna Horbaczewska, Radosław Opoka,
   Łukasz Pawelec, "Dimension of the accumulation set of any hair for the exponential map",
   arXiv:2608.16445, https://arxiv.org/abs/2608.16445. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Basic Definitions, Symbolic Dynamics, Strips, Branches, and Koebe Distortion

This module establishes the foundational complex-analytic and symbolic-dynamical objects for the
study of the exponential map $f(z) = e^z$ in `arXiv:2608.16445`:

* Iterated complex and real exponentials `iterExp` and `iterRealExp`, together with holomorphy
  and chain-rule derivative identities.
* Horizontal strips $P_k = \{z \in \mathbb{C} : (2k - 1)\pi < \mathrm{Im}(z) \le
  (2k + 1)\pi\}$ (`strip`), proving pairwise disjointness, full coverage of $\mathbb{C}$, and
  bijectivity of $\exp$ from $P_k$ onto $\mathbb{C} \setminus \{0\}$.
* Symbolic itineraries `Itinerary`, the shift map $\sigma$ (`shiftItinerary`), itinerary sets
  $\Lambda_{\mathbf{c}}$ (`itinerarySet`) and their partition into bounded, escaping, and
  unbounded non-escaping orbits, as well as the equivalence between the Schleicher--Zimmer and
  Devaney--Krych exponential-boundedness conditions (`isExpBounded_iff_isDevaneyKrychBounded`).
* Half-planes $H_M^+, H_M^-, \tilde{H}_M^+, \tilde{H}_M^-, H_M^{\mathrm{mid}}$, strip rectangles
  $R_k^p$, bisected half-rectangles $R_k^{p,\pm}$ with Jordan-inequality inverse-Lipschitz
  estimates, and iterated principal-logarithm inverse branches $f_{a_0,\ldots,a_{N-1}}^{-N}$
  holomorphic and univalent on the slit plane $\mathbb{C} \setminus (-\infty, f^{N-1}(0)]$.
* The general Koebe Distortion Theorem on any open disk $B(a, r)$ (`koebe_distortion_ball`).

## Source correspondence

In `final.tex` (`arXiv:2608.16445`):

* Section 1 (`\eqref{strips2}`, lines 94--109): `strip`, `exp_bijOn_strip`, `Itinerary`,
  `itinerarySet`, `itineraryBoundedSet`, `itineraryEscapingSet`,
  `itineraryUnboundedNonEscapingSet`, `isExpBounded_iff_isDevaneyKrychBounded`.
* Section 2 (lines 149--167): half-planes, `stripRect`, `halfStripRect`, `expBranch`,
  `iterInvBranch`, `shiftItinerary`, and `\label{thm:Koebe}` (`koebe_distortion_ball`).

## Formalization Notes

None in this module; the bisected half-rectangles `halfStripRect` and slit-plane inverse branches
`iterInvBranch` support the repaired coverings in downstream modules (see `Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology

/-! ### Iterated Complex and Real Exponentials -/

/-- The `n`-th iterate of `Complex.exp`. -/
noncomputable def iterExp (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp^[n] z

/-- The `n`-th iterate of `Real.exp`. -/
noncomputable def iterRealExp (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp^[n] x

lemma iterExp_def (n : ℕ) (z : ℂ) : iterExp n z = Complex.exp^[n] z :=
  rfl

lemma iterRealExp_def (n : ℕ) (x : ℝ) : iterRealExp n x = Real.exp^[n] x :=
  rfl

@[simp]
lemma iterExp_zero (z : ℂ) : iterExp 0 z = z :=
  rfl

@[simp]
lemma iterExp_succ (n : ℕ) (z : ℂ) : iterExp (n + 1) z = Complex.exp (iterExp n z) :=
  Function.iterate_succ_apply' Complex.exp n z

lemma iterExp_succ' (n : ℕ) (z : ℂ) : iterExp (n + 1) z = iterExp n (Complex.exp z) :=
  Function.iterate_succ_apply Complex.exp n z

lemma iterExp_add (m n : ℕ) (z : ℂ) : iterExp (m + n) z = iterExp m (iterExp n z) :=
  Function.iterate_add_apply Complex.exp m n z

@[simp]
lemma iterRealExp_zero (x : ℝ) : iterRealExp 0 x = x :=
  rfl

@[simp]
lemma iterRealExp_succ (n : ℕ) (x : ℝ) :
    iterRealExp (n + 1) x = Real.exp (iterRealExp n x) :=
  Function.iterate_succ_apply' Real.exp n x

lemma iterRealExp_add (m n : ℕ) (x : ℝ) :
    iterRealExp (m + n) x = iterRealExp m (iterRealExp n x) :=
  Function.iterate_add_apply Real.exp m n x

@[simp]
lemma iterExp_ofReal (n : ℕ) (x : ℝ) : iterExp n (x : ℂ) = (iterRealExp n x : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, Complex.ofReal_exp]

lemma iterRealExp_strictMono (n : ℕ) : StrictMono (iterRealExp n) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih =>
    intro x y hxy
    rw [iterRealExp_succ, iterRealExp_succ]
    exact Real.exp_strictMono (ih hxy)

lemma iterRealExp_mono (n : ℕ) : Monotone (iterRealExp n) :=
  (iterRealExp_strictMono n).monotone

lemma self_le_iterRealExp (x : ℝ) (n : ℕ) : x ≤ iterRealExp n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterRealExp_succ]
    exact ih.trans (Real.add_one_le_exp _ |>.trans' (by linarith))

lemma iterRealExp_zero_pos (n : ℕ) : 0 < iterRealExp (n + 1) 0 := by
  rw [iterRealExp_succ]
  exact Real.exp_pos _

lemma iterRealExp_zero_strictMono : StrictMono (fun n : ℕ ↦ iterRealExp n 0) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  induction n with
  | zero =>
    rw [iterRealExp_zero, iterRealExp_succ, iterRealExp_zero]
    exact Real.exp_pos 0
  | succ n ih =>
    rw [iterRealExp_succ, iterRealExp_succ]
    exact Real.exp_strictMono ih

lemma differentiable_iterExp (n : ℕ) : Differentiable ℂ (iterExp n) := by
  induction n with
  | zero => exact differentiable_id
  | succ n ih =>
    intro z
    have hfn : iterExp (n + 1) = fun w ↦ Complex.exp (iterExp n w) := funext (iterExp_succ n)
    rw [hfn]
    exact Complex.differentiableAt_exp.comp z (ih z)

lemma differentiableAt_iterExp (n : ℕ) (z : ℂ) : DifferentiableAt ℂ (iterExp n) z :=
  differentiable_iterExp n z

lemma deriv_iterExp_succ (n : ℕ) (z : ℂ) :
    deriv (iterExp (n + 1)) z = iterExp (n + 1) z * deriv (iterExp n) z := by
  have hfn : iterExp (n + 1) = Complex.exp ∘ iterExp n :=
    funext (iterExp_succ n)
  rw [hfn, ((Complex.hasDerivAt_exp (iterExp n z)).comp z
    (differentiableAt_iterExp n z).hasDerivAt).deriv]
  rfl

lemma norm_deriv_iterExp_eq_prod (n : ℕ) (z : ℂ) :
    ‖deriv (iterExp n) z‖ = ∏ m ∈ Finset.range n, ‖iterExp (m + 1) z‖ := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    change ‖deriv id z‖ = 1
    simp
  | succ n ih =>
    rw [Finset.prod_range_succ, deriv_iterExp_succ, norm_mul, ih, mul_comm]

lemma norm_deriv_iterExp_eq_exp_sum (n : ℕ) (z : ℂ) :
    ‖deriv (iterExp n) z‖ = Real.exp (∑ m ∈ Finset.range n, (iterExp m z).re) := by
  rw [norm_deriv_iterExp_eq_prod]
  simp only [iterExp_succ, Complex.norm_exp, Real.exp_sum]

/-! ### Horizontal Strips and Symbolic Dynamics -/

/-- Horizontal strip $P_k = \{z \in \mathbb{C} : (2k - 1)\pi < \mathrm{Im}(z) \le
(2k + 1)\pi\}$ for $k \in \mathbb{Z}$. -/
def strip (k : ℤ) : Set ℂ :=
  {z : ℂ | ((2 * k - 1 : ℤ) : ℝ) * Real.pi < z.im ∧
    z.im ≤ ((2 * k + 1 : ℤ) : ℝ) * Real.pi}

lemma strip_def (k : ℤ) :
    strip k = {z : ℂ | ((2 * k - 1 : ℤ) : ℝ) * Real.pi < z.im ∧
      z.im ≤ ((2 * k + 1 : ℤ) : ℝ) * Real.pi} :=
  rfl

@[simp]
lemma mem_strip_iff (k : ℤ) (z : ℂ) :
    z ∈ strip k ↔ ((2 * k - 1 : ℤ) : ℝ) * Real.pi < z.im ∧
      z.im ≤ ((2 * k + 1 : ℤ) : ℝ) * Real.pi :=
  Iff.rfl

lemma strip_pairwiseDisjoint : Set.PairwiseDisjoint (Set.univ : Set ℤ) strip := by
  rw [Set.pairwiseDisjoint_iff]
  intro k _ l _ ⟨z, hk, hl⟩
  rw [mem_strip_iff] at hk hl
  by_contra hkl
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · have hle : (2 * k + 1 : ℤ) ≤ 2 * l - 1 := by omega
    have hleR : (((2 * k + 1 : ℤ) : ℝ)) * Real.pi ≤ (((2 * l - 1 : ℤ) : ℝ)) * Real.pi :=
      mul_le_mul_of_nonneg_right (Int.cast_le.mpr hle) Real.pi_pos.le
    linarith
  · have hle : (2 * l + 1 : ℤ) ≤ 2 * k - 1 := by omega
    have hleR : (((2 * l + 1 : ℤ) : ℝ)) * Real.pi ≤ (((2 * k - 1 : ℤ) : ℝ)) * Real.pi :=
      mul_le_mul_of_nonneg_right (Int.cast_le.mpr hle) Real.pi_pos.le
    linarith

lemma exists_mem_strip (z : ℂ) : ∃ k : ℤ, z ∈ strip k := by
  let q : ℝ := (z.im / Real.pi + 1) / 2
  refine ⟨⌈q⌉ - 1, ?_⟩
  rw [mem_strip_iff]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (⌈q⌉ : ℝ) < q + 1 := Int.ceil_lt_add_one q
  have h2 : q ≤ (⌈q⌉ : ℝ) := Int.le_ceil q
  push_cast
  constructor
  · have : (2 * ((⌈q⌉ : ℝ) - 1) - 1) < z.im / Real.pi := by dsimp [q] at h1; linarith
    exact (lt_div_iff₀ hpi).mp this
  · have : z.im / Real.pi ≤ 2 * ((⌈q⌉ : ℝ) - 1) + 1 := by dsimp [q] at h2; linarith
    exact (div_le_iff₀ hpi).mp this

lemma iUnion_strip_eq_univ : (⋃ k : ℤ, strip k) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact exists_mem_strip z

lemma eq_of_mem_strip_of_mem_strip {k l : ℤ} {z : ℂ} (hk : z ∈ strip k) (hl : z ∈ strip l) :
    k = l := by
  by_contra hne
  exact Set.disjoint_left.mp (strip_pairwiseDisjoint (Set.mem_univ k) (Set.mem_univ l) hne) hk hl

/-- The unique strip index $k \in \mathbb{Z}$ such that $z \in P_k$. -/
noncomputable def stripIndex (z : ℂ) : ℤ :=
  (exists_mem_strip z).choose

lemma mem_strip_stripIndex (z : ℂ) : z ∈ strip (stripIndex z) :=
  (exists_mem_strip z).choose_spec

lemma stripIndex_eq_of_mem {k : ℤ} {z : ℂ} (hz : z ∈ strip k) : stripIndex z = k :=
  eq_of_mem_strip_of_mem_strip (mem_strip_stripIndex z) hz

/-- $\exp$ maps each horizontal strip $P_k$ bijectively onto $\mathbb{C} \setminus \{0\}$. -/
theorem exp_bijOn_strip (k : ℤ) : Set.BijOn Complex.exp (strip k) {w : ℂ | w ≠ 0} := by
  refine ⟨fun z _ ↦ Complex.exp_ne_zero z, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hexp
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    rw [mem_strip_iff] at hz₁ hz₂
    have him : z₁.im = z₂.im + (m : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hm
      simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_comm, mul_assoc, mul_left_comm] using this
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        have hlt1 : z₁.im ≤ z₂.im - 2 * Real.pi := by nlinarith [Real.pi_pos]
        have hle2 : ((2 * k + 1 : ℤ) : ℝ) * Real.pi - 2 * Real.pi =
            ((2 * k - 1 : ℤ) : ℝ) * Real.pi := by push_cast; ring
        linarith
      · have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        have hgt1 : z₂.im + 2 * Real.pi ≤ z₁.im := by nlinarith [Real.pi_pos]
        have hle2 : ((2 * k - 1 : ℤ) : ℝ) * Real.pi + 2 * Real.pi =
            ((2 * k + 1 : ℤ) : ℝ) * Real.pi := by push_cast; ring
        linarith
    subst hm0
    simpa using hm
  · intro w hw
    rw [Set.mem_ofPred_eq] at hw
    refine ⟨Complex.log w + (2 * (k : ℝ) * Real.pi) * Complex.I, ?_, ?_⟩
    · rw [mem_strip_iff]
      have him : (Complex.log w + (2 * (k : ℝ) * Real.pi) * Complex.I).im =
          (Complex.log w).im + 2 * (k : ℝ) * Real.pi := by
        simp
      rw [him]
      push_cast
      constructor <;> linarith [Complex.neg_pi_lt_log_im w, Complex.log_im_le_pi w]
    · have hper : Complex.exp ((2 * ((k : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I)) = 1 := by
        rw [show (2 * ((k : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I : ℂ) =
            (k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [Complex.exp_add, Complex.exp_log hw, hper, mul_one]

/-! ### Itineraries, Orbit Decomposition, and Exponential Boundedness -/

/-- A symbolic itinerary is a sequence of strip indices $\mathbf{c} : \mathbb{N} \to \mathbb{Z}$. -/
abbrev Itinerary := ℕ → ℤ

/-- Left-shift map $\sigma(\mathbf{c})_n = \mathbf{c}_{n+1}$ on itineraries. -/
def shiftItinerary (c : Itinerary) : Itinerary :=
  fun n ↦ c (n + 1)

lemma shiftItinerary_def (c : Itinerary) : shiftItinerary c = fun n ↦ c (n + 1) :=
  rfl

@[simp]
lemma shiftItinerary_apply (c : Itinerary) (n : ℕ) : shiftItinerary c n = c (n + 1) :=
  rfl

@[simp]
lemma iterate_shiftItinerary (c : Itinerary) (k n : ℕ) :
    (shiftItinerary^[k] c) n = c (n + k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftItinerary_apply, ih]
    ring_nf

/-- The set $\Lambda_{\mathbf{c}} = \{z \in \mathbb{C} : \forall n \in \mathbb{N},\;
\exp^{[n]}(z) \in P_{\mathbf{c}(n)}\}$ of points with itinerary $\mathbf{c}$. -/
def itinerarySet (c : Itinerary) : Set ℂ :=
  {z : ℂ | ∀ n : ℕ, iterExp n z ∈ strip (c n)}

lemma itinerarySet_def (c : Itinerary) :
    itinerarySet c = {z : ℂ | ∀ n : ℕ, iterExp n z ∈ strip (c n)} :=
  rfl

@[simp]
lemma mem_itinerarySet_iff (c : Itinerary) (z : ℂ) :
    z ∈ itinerarySet c ↔ ∀ n : ℕ, iterExp n z ∈ strip (c n) :=
  Iff.rfl

lemma exp_mem_itinerarySet_shift {c : Itinerary} {z : ℂ} (hz : z ∈ itinerarySet c) :
    Complex.exp z ∈ itinerarySet (shiftItinerary c) := by
  intro n
  rw [shiftItinerary_apply, ← iterExp_succ']
  exact hz (n + 1)

lemma iterExp_mem_itinerarySet_shift {c : Itinerary} {z : ℂ} (hz : z ∈ itinerarySet c) (k : ℕ) :
    iterExp k z ∈ itinerarySet (shiftItinerary^[k] c) := by
  intro n
  rw [iterate_shiftItinerary, ← iterExp_add]
  exact hz (n + k)

/-- Bounded-orbit part $\Lambda_{\mathbf{c}}^{\mathrm{bd}}$ of $\Lambda_{\mathbf{c}}$. -/
def itineraryBoundedSet (c : Itinerary) : Set ℂ :=
  {z ∈ itinerarySet c | Bornology.IsBounded (Set.range fun n ↦ iterExp n z)}

/-- Escaping-orbit part $\Lambda_{\mathbf{c}}^{\infty}$ of $\Lambda_{\mathbf{c}}$. -/
def itineraryEscapingSet (c : Itinerary) : Set ℂ :=
  {z ∈ itinerarySet c |
    Filter.Tendsto (fun n ↦ ‖iterExp n z‖) Filter.atTop Filter.atTop}

/-- Unbounded non-escaping part $\Lambda_{\mathbf{c}}^{\mathrm{ubd}}$ of $\Lambda_{\mathbf{c}}$. -/
def itineraryUnboundedNonEscapingSet (c : Itinerary) : Set ℂ :=
  {z ∈ itinerarySet c |
    ¬ Bornology.IsBounded (Set.range fun n ↦ iterExp n z) ∧
    ¬ Filter.Tendsto (fun n ↦ ‖iterExp n z‖) Filter.atTop Filter.atTop}

lemma itineraryBoundedSet_def (c : Itinerary) :
    itineraryBoundedSet c =
      {z ∈ itinerarySet c | Bornology.IsBounded (Set.range fun n ↦ iterExp n z)} :=
  rfl

lemma itineraryEscapingSet_def (c : Itinerary) :
    itineraryEscapingSet c =
      {z ∈ itinerarySet c |
        Filter.Tendsto (fun n ↦ ‖iterExp n z‖) Filter.atTop Filter.atTop} :=
  rfl

lemma itineraryUnboundedNonEscapingSet_def (c : Itinerary) :
    itineraryUnboundedNonEscapingSet c =
      {z ∈ itinerarySet c |
        ¬ Bornology.IsBounded (Set.range fun n ↦ iterExp n z) ∧
        ¬ Filter.Tendsto (fun n ↦ ‖iterExp n z‖) Filter.atTop Filter.atTop} :=
  rfl

lemma itinerarySet_eq_union (c : Itinerary) :
    itinerarySet c =
      itineraryBoundedSet c ∪ itineraryUnboundedNonEscapingSet c ∪ itineraryEscapingSet c := by
  ext z
  simp only [itineraryBoundedSet, itineraryUnboundedNonEscapingSet, itineraryEscapingSet,
    Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro hz
    by_cases hbd : Bornology.IsBounded (Set.range fun n ↦ iterExp n z)
    · exact Or.inl (Or.inl ⟨hz, hbd⟩)
    · by_cases hesc : Filter.Tendsto (fun n ↦ ‖iterExp n z‖) Filter.atTop Filter.atTop
      · exact Or.inr ⟨hz, hesc⟩
      · exact Or.inl (Or.inr ⟨hz, hbd, hesc⟩)
  · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz

lemma itineraryEscapingSet_subset (c : Itinerary) : itineraryEscapingSet c ⊆ itinerarySet c :=
  fun _ hz ↦ hz.1

lemma itineraryBoundedSet_subset (c : Itinerary) : itineraryBoundedSet c ⊆ itinerarySet c :=
  fun _ hz ↦ hz.1

/-- The Schleicher--Zimmer comparison map $F(t) = e^t - 1$. -/
noncomputable def schleicherZimmerMap (t : ℝ) : ℝ :=
  Real.exp t - 1

lemma schleicherZimmerMap_def (t : ℝ) : schleicherZimmerMap t = Real.exp t - 1 :=
  rfl

/-- An itinerary $\mathbf{c}$ is exponentially bounded (Schleicher--Zimmer) if there exist
$A, x > 0$ such that $|\mathbf{c}(k)| < A F^{[k]}(x)$ for all $k \in \mathbb{N}$, where
$F(t) = e^t - 1$. -/
def IsExpBounded (c : Itinerary) : Prop :=
  ∃ A > (0 : ℝ), ∃ x > (0 : ℝ), ∀ k : ℕ, |(c k : ℝ)| < A * (schleicherZimmerMap^[k] x)

lemma isExpBounded_def (c : Itinerary) :
    IsExpBounded c ↔
      ∃ A > (0 : ℝ), ∃ x > (0 : ℝ), ∀ k : ℕ, |(c k : ℝ)| < A * (schleicherZimmerMap^[k] x) :=
  Iff.rfl

/-- An itinerary $\mathbf{c}$ is Devaney--Krych bounded if there exists $x \in \mathbb{R}$ such
that $2\pi |\mathbf{c}(n)| \le \exp^{[n]}(x)$ for all $n \in \mathbb{N}$. -/
def IsDevaneyKrychBounded (c : Itinerary) : Prop :=
  ∃ x : ℝ, ∀ n : ℕ, 2 * Real.pi * |(c n : ℝ)| ≤ iterRealExp n x

lemma isDevaneyKrychBounded_def (c : Itinerary) :
    IsDevaneyKrychBounded c ↔ ∃ x : ℝ, ∀ n : ℕ, 2 * Real.pi * |(c n : ℝ)| ≤ iterRealExp n x :=
  Iff.rfl

private lemma iterate_schleicherZimmerMap_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    0 < schleicherZimmerMap^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply', schleicherZimmerMap]
    linarith [Real.one_lt_exp_iff.mpr ih]

private lemma iterate_schleicherZimmerMap_le_iterRealExp {x : ℝ} (k : ℕ) :
    schleicherZimmerMap^[k] x ≤ iterRealExp k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', schleicherZimmerMap, iterRealExp_succ]
    linarith [Real.exp_le_exp.mpr ih]

private lemma one_le_iterRealExp_of_one_le {u : ℝ} (hu : 1 ≤ u) (k : ℕ) :
    1 ≤ iterRealExp k u := by
  induction k with
  | zero => exact hu
  | succ _ ih =>
    rw [iterRealExp_succ]
    exact Real.one_le_exp (by linarith)

private lemma iterRealExp_add_two_le_iterate_schleicherZimmerMap {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    iterRealExp k x + 2 ≤ schleicherZimmerMap^[k] (x + 2) := by
  induction k with
  | zero => simp [iterRealExp]
  | succ k ih =>
    rw [iterRealExp_succ, Function.iterate_succ_apply', schleicherZimmerMap]
    have hk : 1 ≤ iterRealExp k x := one_le_iterRealExp_of_one_le hx k
    have hexp1 : 1 ≤ Real.exp (iterRealExp k x) := Real.one_le_exp (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hmul : 4 * Real.exp (iterRealExp k x) ≤ Real.exp (iterRealExp k x) * Real.exp 2 := by
      nlinarith
    rw [← Real.exp_add] at hmul
    have hmon : Real.exp (iterRealExp k x + 2) ≤ Real.exp (schleicherZimmerMap^[k] (x + 2)) :=
      Real.exp_le_exp.mpr ih
    linarith

lemma isExpBounded_shift {c : Itinerary} (hc : IsExpBounded c) :
    IsExpBounded (shiftItinerary c) := by
  rcases hc with ⟨A, hA, x, hx, hcx⟩
  refine ⟨A, hA, schleicherZimmerMap x, iterate_schleicherZimmerMap_pos hx 1, fun k ↦ ?_⟩
  rw [shiftItinerary_apply, ← Function.iterate_succ_apply]
  exact hcx (k + 1)

/-- The Schleicher--Zimmer and Devaney--Krych conditions for an itinerary to be exponentially
bounded are equivalent. -/
theorem isExpBounded_iff_isDevaneyKrychBounded (c : Itinerary) :
    IsExpBounded c ↔ IsDevaneyKrychBounded c := by
  constructor
  · rintro ⟨A, hA, x, hx, hcx⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (A * (2 * Real.pi))
    have hpi : 0 < 2 * Real.pi := by positivity
    refine ⟨iterRealExp m (max x 1), fun k ↦ ?_⟩
    have h1 : 2 * Real.pi * |(c k : ℝ)| ≤ (2 * Real.pi * A) * (schleicherZimmerMap^[k] x) := by
      have hlt := hcx k
      nlinarith
    have h2 : schleicherZimmerMap^[k] x ≤ iterRealExp k x :=
      iterate_schleicherZimmerMap_le_iterRealExp k
    have h3 : (2 * Real.pi * A) * iterRealExp k x ≤ iterRealExp m (iterRealExp k (max x 1)) := by
      have hkm : iterRealExp k x ≤ iterRealExp k (max x 1) := iterRealExp_mono k (le_max_left x 1)
      have hge1 : 1 ≤ iterRealExp k (max x 1) := one_le_iterRealExp_of_one_le (le_max_right x 1) k
      have hm_grow : ∀ n : ℕ, (n : ℝ) * iterRealExp k (max x 1) ≤
          iterRealExp n (iterRealExp k (max x 1)) := by
        intro n
        induction n with
        | zero => simp; linarith
        | succ n ihn =>
          rw [iterRealExp_succ]
          push_cast
          have hn1 : 1 ≤ iterRealExp n (iterRealExp k (max x 1)) :=
            one_le_iterRealExp_of_one_le hge1 n
          have he2 : 2 * iterRealExp n (iterRealExp k (max x 1)) ≤
              Real.exp (iterRealExp n (iterRealExp k (max x 1))) := by
            have hlin := Real.add_one_le_exp (iterRealExp n (iterRealExp k (max x 1)) - 1)
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hdecomp : Real.exp (iterRealExp n (iterRealExp k (max x 1))) =
                Real.exp (iterRealExp n (iterRealExp k (max x 1)) - 1) * Real.exp 1 := by
              rw [← Real.exp_add, sub_add_cancel]
            rw [hdecomp]
            nlinarith
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul, iterRealExp_zero] at ihn ⊢
            linarith [Real.add_one_le_exp (iterRealExp k (max x 1))]
          · have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
            have hu_le : iterRealExp k (max x 1) ≤ (n : ℝ) * iterRealExp k (max x 1) :=
              le_mul_of_one_le_left (by linarith) hn_ge1
            linarith
      have hmul : (2 * Real.pi * A) * iterRealExp k (max x 1) ≤
          (m : ℝ) * iterRealExp k (max x 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hleft : (2 * Real.pi * A) * iterRealExp k x ≤
          (2 * Real.pi * A) * iterRealExp k (max x 1) :=
        mul_le_mul_of_nonneg_left hkm (by positivity)
      exact hleft.trans (hmul.trans (hm_grow m))
    rw [← iterRealExp_add, add_comm m k, iterRealExp_add] at h3
    have h4 : (2 * Real.pi * A) * (schleicherZimmerMap^[k] x) ≤
        (2 * Real.pi * A) * iterRealExp k x :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  · rintro ⟨x, hx⟩
    let y : ℝ := max x 1 + 2
    have hy : 0 < y := by positivity
    refine ⟨1, one_pos, y, hy, fun k ↦ ?_⟩
    rw [one_mul]
    have h1 : 2 * Real.pi * |(c k : ℝ)| ≤ iterRealExp k x := hx k
    have h2 : iterRealExp k x ≤ iterRealExp k (max x 1) := iterRealExp_mono k (le_max_left x 1)
    have h3 : iterRealExp k (max x 1) + 2 ≤ schleicherZimmerMap^[k] y :=
      iterRealExp_add_two_le_iterate_schleicherZimmerMap (le_max_right x 1) k
    have hpi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hc_le : |(c k : ℝ)| ≤ 2 * |(c k : ℝ)| := by linarith [abs_nonneg (c k : ℝ)]
    have h2pi : 2 * |(c k : ℝ)| ≤ 2 * Real.pi * |(c k : ℝ)| :=
      mul_le_mul_of_nonneg_right hpi (abs_nonneg _)
    linarith

/-! ### Half-Planes, Strip Rectangles, Bisected Rectangles, and Inverse Branches -/

/-- Closed right half-plane $H_M^+ = \{z \in \mathbb{C} : \mathrm{Re}(z) \ge M\}$. -/
def closedRightHalfPlane (M : ℝ) : Set ℂ :=
  {z : ℂ | M ≤ z.re}

/-- Closed left half-plane $H_M^- = \{z \in \mathbb{C} : \mathrm{Re}(z) \le M\}$. -/
def closedLeftHalfPlane (M : ℝ) : Set ℂ :=
  {z : ℂ | z.re ≤ M}

/-- Open right half-plane $\tilde{H}_M^+ = \{z \in \mathbb{C} : \mathrm{Re}(z) > M\}$. -/
def openRightHalfPlane (M : ℝ) : Set ℂ :=
  {z : ℂ | M < z.re}

/-- Open left half-plane $\tilde{H}_M^- = \{z \in \mathbb{C} : \mathrm{Re}(z) < M\}$. -/
def openLeftHalfPlane (M : ℝ) : Set ℂ :=
  {z : ℂ | z.re < M}

/-- Central strip $H_M^{\mathrm{mid}} = \{z \in \mathbb{C} : |\mathrm{Re}(z)| < M\}$. -/
def midStrip (M : ℝ) : Set ℂ :=
  {z : ℂ | |z.re| < M}

@[simp]
lemma mem_closedRightHalfPlane_iff (M : ℝ) (z : ℂ) :
    z ∈ closedRightHalfPlane M ↔ M ≤ z.re :=
  Iff.rfl

@[simp]
lemma mem_closedLeftHalfPlane_iff (M : ℝ) (z : ℂ) :
    z ∈ closedLeftHalfPlane M ↔ z.re ≤ M :=
  Iff.rfl

@[simp]
lemma mem_openRightHalfPlane_iff (M : ℝ) (z : ℂ) :
    z ∈ openRightHalfPlane M ↔ M < z.re :=
  Iff.rfl

@[simp]
lemma mem_openLeftHalfPlane_iff (M : ℝ) (z : ℂ) :
    z ∈ openLeftHalfPlane M ↔ z.re < M :=
  Iff.rfl

@[simp]
lemma mem_midStrip_iff (M : ℝ) (z : ℂ) :
    z ∈ midStrip M ↔ |z.re| < M :=
  Iff.rfl

lemma closedRightHalfPlane_disjoint_openLeftHalfPlane (M : ℝ) :
    Disjoint (closedRightHalfPlane M) (openLeftHalfPlane M) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  rw [mem_closedRightHalfPlane_iff] at h1
  rw [mem_openLeftHalfPlane_iff] at h2
  linarith

lemma midStrip_subset_openLeftHalfPlane (M : ℝ) : midStrip M ⊆ openLeftHalfPlane M := by
  intro z hz
  rw [mem_midStrip_iff] at hz
  rw [mem_openLeftHalfPlane_iff]
  exact (abs_lt.mp hz).2

/-- Rectangle $R_k^p = \{z \in P_p : k \le \mathrm{Re}(z) < k + 1\}$ for
$k, p \in \mathbb{Z}$. -/
def stripRect (k p : ℤ) : Set ℂ :=
  {z : ℂ | z ∈ strip p ∧ (k : ℝ) ≤ z.re ∧ z.re < (k + 1 : ℝ)}

lemma stripRect_def (k p : ℤ) :
    stripRect k p = {z : ℂ | z ∈ strip p ∧ (k : ℝ) ≤ z.re ∧ z.re < (k + 1 : ℝ)} :=
  rfl

@[simp]
lemma mem_stripRect_iff (k p : ℤ) (z : ℂ) :
    z ∈ stripRect k p ↔ z ∈ strip p ∧ (k : ℝ) ≤ z.re ∧ z.re < (k + 1 : ℝ) :=
  Iff.rfl

lemma exists_mem_stripRect (z : ℂ) : ∃ k p : ℤ, z ∈ stripRect k p :=
  ⟨⌊z.re⌋, stripIndex z, mem_strip_stripIndex z, Int.floor_le z.re, Int.lt_floor_add_one z.re⟩

/-- Bisected half-rectangle $R_k^{p, \sigma}$ obtained by splitting $R_k^p$ along
$\mathrm{Im}(z) = 2p\pi$: `true` selects $\{2p\pi \le \mathrm{Im}(z) \le (2p+1)\pi\}$
and `false` selects $\{(2p-1)\pi < \mathrm{Im}(z) < 2p\pi\}$. -/
def halfStripRect (k p : ℤ) (upper : Bool) : Set ℂ :=
  {z : ℂ | z ∈ stripRect k p ∧
    if upper then (2 * p : ℝ) * Real.pi ≤ z.im else z.im < (2 * p : ℝ) * Real.pi}

lemma halfStripRect_def (k p : ℤ) (upper : Bool) :
    halfStripRect k p upper = {z : ℂ | z ∈ stripRect k p ∧
      if upper then (2 * p : ℝ) * Real.pi ≤ z.im else z.im < (2 * p : ℝ) * Real.pi} :=
  rfl

@[simp]
lemma mem_halfStripRect_iff (k p : ℤ) (upper : Bool) (z : ℂ) :
    z ∈ halfStripRect k p upper ↔ z ∈ stripRect k p ∧
      if upper then (2 * p : ℝ) * Real.pi ≤ z.im else z.im < (2 * p : ℝ) * Real.pi :=
  Iff.rfl

lemma stripRect_eq_union_halfStripRect (k p : ℤ) :
    stripRect k p = halfStripRect k p true ∪ halfStripRect k p false := by
  ext z
  simp only [mem_halfStripRect_iff, Set.mem_union, ite_true]
  by_cases h : (2 * p : ℝ) * Real.pi ≤ z.im
  · simp [h]
  · have hlt : z.im < (2 * p : ℝ) * Real.pi := lt_of_not_ge h
    simp [h, hlt]

lemma halfStripRect_subset_stripRect (k p : ℤ) (upper : Bool) :
    halfStripRect k p upper ⊆ stripRect k p :=
  fun _ hz ↦ hz.1

lemma im_sub_abs_le_pi_of_mem_halfStripRect {k p : ℤ} {upper : Bool} {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ halfStripRect k p upper) (h₂ : z₂ ∈ halfStripRect k p upper) :
    |z₁.im - z₂.im| ≤ Real.pi := by
  rcases h₁ with ⟨⟨h1s, _⟩, h1u⟩
  rcases h₂ with ⟨⟨h2s, _⟩, h2u⟩
  rw [mem_strip_iff] at h1s h2s
  push_cast at h1s h2s
  cases upper
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1u h2u
    rw [abs_sub_le_iff]
    constructor <;> linarith [h1s.1, h2s.1]
  · simp only [↓reduceIte] at h1u h2u
    rw [abs_sub_le_iff]
    constructor <;> linarith [h1s.2, h2s.2]

/-- Jordan's inequality on $[-\pi/2, \pi/2]$: $\frac{2}{\pi} |t| \le |\sin t|$. -/
lemma two_div_pi_mul_abs_le_abs_sin {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    2 / Real.pi * |t| ≤ |Real.sin t| := by
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht ⊢
    exact (Real.mul_le_sin ht0 ht).trans (le_abs_self _)
  · rw [abs_of_nonpos ht0] at ht ⊢
    have h1 := Real.mul_le_sin (neg_nonneg.mpr ht0) ht
    rw [Real.sin_neg] at h1
    exact h1.trans (neg_le_abs _)

/-- On any bisected half-rectangle $R_k^{p, \sigma}$, $\exp$ satisfies the lower Lipschitz bound
$|z_1 - z_2| \le \frac{\pi}{2} e^{-k} |e^{z_1} - e^{z_2}|$. -/
theorem norm_sub_le_of_mem_halfStripRect {k p : ℤ} {upper : Bool} {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ halfStripRect k p upper) (h₂ : z₂ ∈ halfStripRect k p upper) :
    ‖z₁ - z₂‖ ≤ Real.pi / 2 * Real.exp (-k) * ‖Complex.exp z₁ - Complex.exp z₂‖ := by
  have him : |z₁.im - z₂.im| ≤ Real.pi := im_sub_abs_le_pi_of_mem_halfStripRect h₁ h₂
  have hk₁ : (k : ℝ) ≤ z₁.re := h₁.1.2.1
  have hk₂ : (k : ℝ) ≤ z₂.re := h₂.1.2.1
  have hnormSq : ‖Complex.exp z₁ - Complex.exp z₂‖ ^ 2 =
      (Real.exp z₁.re - Real.exp z₂.re) ^ 2 +
      4 * Real.exp (z₁.re + z₂.re) * Real.sin ((z₁.im - z₂.im) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im]
    have hcos : Real.cos (z₁.im - z₂.im) = 1 - 2 * Real.sin ((z₁.im - z₂.im) / 2) ^ 2 := by
      have := Real.cos_two_mul ((z₁.im - z₂.im) / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      linarith [Real.sin_sq_add_cos_sq ((z₁.im - z₂.im) / 2)]
    have hsub : Real.cos z₁.im * Real.cos z₂.im + Real.sin z₁.im * Real.sin z₂.im =
        Real.cos (z₁.im - z₂.im) := (Real.cos_sub z₁.im z₂.im).symm
    rw [Real.exp_add]
    calc (Real.exp z₁.re * Real.cos z₁.im - Real.exp z₂.re * Real.cos z₂.im) *
          (Real.exp z₁.re * Real.cos z₁.im - Real.exp z₂.re * Real.cos z₂.im) +
        (Real.exp z₁.re * Real.sin z₁.im - Real.exp z₂.re * Real.sin z₂.im) *
          (Real.exp z₁.re * Real.sin z₁.im - Real.exp z₂.re * Real.sin z₂.im)
        = Real.exp z₁.re ^ 2 * (Real.cos z₁.im ^ 2 + Real.sin z₁.im ^ 2) +
          Real.exp z₂.re ^ 2 * (Real.cos z₂.im ^ 2 + Real.sin z₂.im ^ 2) -
          2 * Real.exp z₁.re * Real.exp z₂.re *
            (Real.cos z₁.im * Real.cos z₂.im + Real.sin z₁.im * Real.sin z₂.im) := by ring
      _ = Real.exp z₁.re ^ 2 + Real.exp z₂.re ^ 2 -
          2 * Real.exp z₁.re * Real.exp z₂.re * Real.cos (z₁.im - z₂.im) := by
          rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, hsub]; ring
      _ = (Real.exp z₁.re - Real.exp z₂.re) ^ 2 +
          4 * (Real.exp z₁.re * Real.exp z₂.re) * Real.sin ((z₁.im - z₂.im) / 2) ^ 2 := by
          rw [hcos]; ring
  have hexp_re : Real.exp (2 * (k : ℝ)) * (z₁.re - z₂.re) ^ 2 ≤
      (Real.exp z₁.re - Real.exp z₂.re) ^ 2 := by
    have hmul : Real.exp (k : ℝ) * |z₁.re - z₂.re| ≤ |Real.exp z₁.re - Real.exp z₂.re| := by
      rcases le_total z₁.re z₂.re with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle),
          abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)), neg_sub, neg_sub]
        have hlin := Real.add_one_le_exp (z₂.re - z₁.re)
        have hexp_diff : Real.exp z₂.re - Real.exp z₁.re =
            Real.exp z₁.re * (Real.exp (z₂.re - z₁.re) - 1) := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
        rw [hexp_diff]
        have hk_exp : Real.exp (k : ℝ) ≤ Real.exp z₁.re := Real.exp_le_exp.mpr hk₁
        nlinarith [Real.exp_pos (k : ℝ)]
      · rw [abs_of_nonneg (sub_nonneg.mpr hle),
          abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))]
        have hlin := Real.add_one_le_exp (z₁.re - z₂.re)
        have hexp_diff : Real.exp z₁.re - Real.exp z₂.re =
            Real.exp z₂.re * (Real.exp (z₁.re - z₂.re) - 1) := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
        rw [hexp_diff]
        have hk_exp : Real.exp (k : ℝ) ≤ Real.exp z₂.re := Real.exp_le_exp.mpr hk₂
        nlinarith [Real.exp_pos (k : ℝ)]
    have hsq : (Real.exp (k : ℝ) * |z₁.re - z₂.re|) ^ 2 ≤ |Real.exp z₁.re - Real.exp z₂.re| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, sq_abs, sq_abs, ← Real.exp_nat_mul] at hsq
    simpa [two_mul] using hsq
  have hsin_im : 4 / Real.pi ^ 2 * Real.exp (2 * (k : ℝ)) * (z₁.im - z₂.im) ^ 2 ≤
      4 * Real.exp (z₁.re + z₂.re) * Real.sin ((z₁.im - z₂.im) / 2) ^ 2 := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hhalf : |(z₁.im - z₂.im) / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos h2pos]
      exact div_le_div_of_nonneg_right him h2pos.le
    have hj := two_div_pi_mul_abs_le_abs_sin hhalf
    have hjsq : (2 / Real.pi * |(z₁.im - z₂.im) / 2|) ^ 2 ≤
        |Real.sin ((z₁.im - z₂.im) / 2)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hj 2
    rw [sq_abs] at hjsq
    have hexp_kl : Real.exp (2 * (k : ℝ)) ≤ Real.exp (z₁.re + z₂.re) :=
      Real.exp_le_exp.mpr (by linarith)
    have h4sin : 4 / Real.pi ^ 2 * (z₁.im - z₂.im) ^ 2 ≤
        4 * Real.sin ((z₁.im - z₂.im) / 2) ^ 2 := by
      have habs_div : |(z₁.im - z₂.im) / 2| = |z₁.im - z₂.im| / 2 := by
        rw [abs_div, abs_of_pos h2pos]
      rw [habs_div] at hjsq
      have hsq_eq : 4 / Real.pi ^ 2 * (z₁.im - z₂.im) ^ 2 =
          4 * (2 / Real.pi * (|z₁.im - z₂.im| / 2)) ^ 2 := by
        rw [← sq_abs (z₁.im - z₂.im)]
        ring
      linarith
    calc 4 / Real.pi ^ 2 * Real.exp (2 * (k : ℝ)) * (z₁.im - z₂.im) ^ 2
        = Real.exp (2 * (k : ℝ)) * (4 / Real.pi ^ 2 * (z₁.im - z₂.im) ^ 2) := by ring
      _ ≤ Real.exp (z₁.re + z₂.re) * (4 * Real.sin ((z₁.im - z₂.im) / 2) ^ 2) :=
          mul_le_mul hexp_kl h4sin (by positivity) (Real.exp_pos _).le
      _ = 4 * Real.exp (z₁.re + z₂.re) * Real.sin ((z₁.im - z₂.im) / 2) ^ 2 := by ring
  have hpi4 : (4 / Real.pi ^ 2 : ℝ) ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
    nlinarith [Real.two_le_pi]
  have hcomb : 4 / Real.pi ^ 2 * Real.exp (2 * (k : ℝ)) * ‖z₁ - z₂‖ ^ 2 ≤
      ‖Complex.exp z₁ - Complex.exp z₂‖ ^ 2 := by
    have hzsq : ‖z₁ - z₂‖ ^ 2 = (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hre_part : 4 / Real.pi ^ 2 * Real.exp (2 * (k : ℝ)) * (z₁.re - z₂.re) ^ 2 ≤
        Real.exp (2 * (k : ℝ)) * (z₁.re - z₂.re) ^ 2 := by
      have : 0 ≤ Real.exp (2 * (k : ℝ)) * (z₁.re - z₂.re) ^ 2 := by positivity
      calc 4 / Real.pi ^ 2 * Real.exp (2 * (k : ℝ)) * (z₁.re - z₂.re) ^ 2
          = (4 / Real.pi ^ 2) * (Real.exp (2 * (k : ℝ)) * (z₁.re - z₂.re) ^ 2) := by ring
        _ ≤ 1 * (Real.exp (2 * (k : ℝ)) * (z₁.re - z₂.re) ^ 2) :=
            mul_le_mul_of_nonneg_right hpi4 this
        _ = Real.exp (2 * (k : ℝ)) * (z₁.re - z₂.re) ^ 2 := one_mul _
    rw [hzsq, hnormSq]
    linarith
  have hsqrt : (2 / Real.pi * Real.exp (k : ℝ)) * ‖z₁ - z₂‖ ≤
      ‖Complex.exp z₁ - Complex.exp z₂‖ := by
    have hsq2 : ((2 / Real.pi * Real.exp (k : ℝ)) * ‖z₁ - z₂‖) ^ 2 ≤
        ‖Complex.exp z₁ - Complex.exp z₂‖ ^ 2 := by
      calc ((2 / Real.pi * Real.exp (k : ℝ)) * ‖z₁ - z₂‖) ^ 2
          = 4 / Real.pi ^ 2 * (Real.exp (k : ℝ)) ^ 2 * ‖z₁ - z₂‖ ^ 2 := by ring
        _ = 4 / Real.pi ^ 2 * Real.exp (2 * (k : ℝ)) * ‖z₁ - z₂‖ ^ 2 := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ ‖Complex.exp z₁ - Complex.exp z₂‖ ^ 2 := hcomb
    exact (abs_le_of_sq_le_sq' hsq2 (norm_nonneg _)).2
  have hinv : Real.pi / 2 * Real.exp (-k) * ((2 / Real.pi * Real.exp (k : ℝ)) * ‖z₁ - z₂‖) =
      ‖z₁ - z₂‖ := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc Real.pi / 2 * Real.exp (-k) * ((2 / Real.pi * Real.exp (k : ℝ)) * ‖z₁ - z₂‖)
        = (Real.pi / 2 * (2 / Real.pi)) * (Real.exp (-k) * Real.exp k) * ‖z₁ - z₂‖ := by ring
      _ = 1 * 1 * ‖z₁ - z₂‖ := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          field_simp [hpi_ne]
      _ = ‖z₁ - z₂‖ := by ring
  calc ‖z₁ - z₂‖
      = Real.pi / 2 * Real.exp (-k) * ((2 / Real.pi * Real.exp (k : ℝ)) * ‖z₁ - z₂‖) := hinv.symm
    _ ≤ Real.pi / 2 * Real.exp (-k) * ‖Complex.exp z₁ - Complex.exp z₂‖ :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)

lemma diam_halfStripRect_le (k p : ℤ) (upper : Bool) :
    Metric.diam (halfStripRect k p upper) ≤
      Real.pi / 2 * (Real.exp 1 * Real.sqrt (1 + Real.pi ^ 2)) := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [Complex.dist_eq]
  have h1 : ‖z₁ - z₂‖ ≤ Real.sqrt (1 + Real.pi ^ 2) := by
    have hre : |z₁.re - z₂.re| ≤ 1 := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hz₁.1.2.1, hz₁.1.2.2, hz₂.1.2.1, hz₂.1.2.2]
    have him : |z₁.im - z₂.im| ≤ Real.pi := im_sub_abs_le_pi_of_mem_halfStripRect hz₁ hz₂
    have hsq : ‖z₁ - z₂‖ ^ 2 ≤ 1 + Real.pi ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      nlinarith [sq_abs (z₁.re - z₂.re), sq_abs (z₁.im - z₂.im),
        pow_le_pow_left₀ (abs_nonneg (z₁.re - z₂.re)) hre 2,
        pow_le_pow_left₀ (abs_nonneg (z₁.im - z₂.im)) him 2]
    exact Real.le_sqrt_of_sq_le hsq
  have hpi : 1 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h2 : Real.sqrt (1 + Real.pi ^ 2) ≤ Real.exp 1 * Real.sqrt (1 + Real.pi ^ 2) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) hexp
  exact h1.trans (h2.trans (le_mul_of_one_le_left (by positivity) hpi))

lemma diam_halfStripRect_le_four (k p : ℤ) (upper : Bool) :
    Metric.diam (halfStripRect k p upper) ≤ 4 := by
  refine Metric.diam_le_of_forall_dist_le (by norm_num) fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [Complex.dist_eq]
  have hre : |z₁.re - z₂.re| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hz₁.1.2.1, hz₁.1.2.2, hz₂.1.2.1, hz₂.1.2.2]
  have him : |z₁.im - z₂.im| ≤ Real.pi := im_sub_abs_le_pi_of_mem_halfStripRect hz₁ hz₂
  have hpi_le : Real.pi ≤ 7 / 2 := by linarith [Real.pi_lt_d2]
  have hsq : ‖z₁ - z₂‖ ^ 2 ≤ 4 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    have h1 : (z₁.re - z₂.re) ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (z₁.re - z₂.re)) hre 2
    have h2 : (z₁.im - z₂.im) ^ 2 ≤ Real.pi ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (z₁.im - z₂.im)) him 2
    have h3 : Real.pi ^ 2 ≤ (7 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ Real.pi_pos.le hpi_le 2
    linarith
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by norm_num))

/-! ### Principal Inverse Branches on Slit Planes -/

/-- The principal inverse branch $f_k^{-1}(w) = \mathrm{Log}(w) + 2k\pi i$ into strip
$P_k$. -/
noncomputable def expBranch (k : ℤ) (w : ℂ) : ℂ :=
  Complex.log w + (2 * (k : ℝ) * Real.pi) * Complex.I

lemma expBranch_def (k : ℤ) (w : ℂ) :
    expBranch k w = Complex.log w + (2 * (k : ℝ) * Real.pi) * Complex.I :=
  rfl

/-- The slit plane $\mathbb{C} \setminus (-\infty, a]$ for $a \in \mathbb{R}$. -/
def slitPlaneAt (a : ℝ) : Set ℂ :=
  {w : ℂ | w.im ≠ 0 ∨ a < w.re}

@[simp]
lemma mem_slitPlaneAt_iff (a : ℝ) (w : ℂ) :
    w ∈ slitPlaneAt a ↔ w.im ≠ 0 ∨ a < w.re :=
  Iff.rfl

lemma isOpen_slitPlaneAt (a : ℝ) : IsOpen (slitPlaneAt a) :=
  (isOpen_ne.preimage Complex.continuous_im).union
    (isOpen_Ioi.preimage Complex.continuous_re)

lemma slitPlaneAt_subset_slitPlane {a : ℝ} (ha : 0 ≤ a) :
    slitPlaneAt a ⊆ Complex.slitPlane := by
  intro w hw
  rw [Complex.mem_slitPlane_iff]
  rcases hw with him | hre
  · exact Or.inr him
  · exact Or.inl (by linarith)

lemma slitPlaneAt_antitone {a b : ℝ} (hab : a ≤ b) : slitPlaneAt b ⊆ slitPlaneAt a := by
  intro w hw
  rcases hw with him | hre
  · exact Or.inl him
  · exact Or.inr (lt_of_le_of_lt hab hre)

lemma differentiableOn_expBranch (k : ℤ) {a : ℝ} (ha : 0 ≤ a) :
    DifferentiableOn ℂ (expBranch k) (slitPlaneAt a) := by
  intro w hw
  exact (Complex.differentiableAt_log (slitPlaneAt_subset_slitPlane ha hw)).add_const _
    |>.differentiableWithinAt

lemma exp_expBranch {k : ℤ} {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    Complex.exp (expBranch k w) = w := by
  rw [expBranch_def, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hw)]
  have hexp : Complex.exp (2 * ((k : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I) = 1 := by
    rw [show (2 * ((k : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I : ℂ) =
        (k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, mul_one]

lemma expBranch_mapsTo_slitPlaneAt (k : ℤ) (m : ℕ) :
    Set.MapsTo (expBranch k) (slitPlaneAt (iterRealExp (m + 1) 0))
      (slitPlaneAt (iterRealExp m 0)) := by
  intro w hw
  rw [mem_slitPlaneAt_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨him, hre⟩
  have hlog_im : (Complex.log w).im + 2 * (k : ℝ) * Real.pi = 0 := by
    simpa [expBranch_def] using him
  have hk0 : k = 0 := by
    by_contra hk
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith [Real.pi_pos, Complex.neg_pi_lt_log_im w, Complex.log_im_le_pi w]
    · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith [Real.pi_pos, Complex.neg_pi_lt_log_im w, Complex.log_im_le_pi w]
  subst hk0
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hlog_im
  have hw_slit : w ∈ Complex.slitPlane :=
    slitPlaneAt_subset_slitPlane (iterRealExp_zero_pos m).le hw
  have hw_eq : Complex.exp (Complex.log w) = w :=
    Complex.exp_log (Complex.slitPlane_ne_zero hw_slit)
  have hw_im : w.im = 0 := by
    rw [← hw_eq, Complex.exp_im, hlog_im, Real.sin_zero, mul_zero]
  have hw_re : w.re ≤ iterRealExp (m + 1) 0 := by
    have hlog_re : (Complex.log w).re ≤ iterRealExp m 0 := by
      simpa [expBranch_def] using hre
    rw [← hw_eq, Complex.exp_re, hlog_im, Real.cos_zero, mul_one, iterRealExp_succ]
    exact Real.exp_le_exp.mpr hlog_re
  rcases hw with hw_ne | hw_gt
  · exact hw_ne hw_im
  · linarith

lemma expBranch_mem_strip {k : ℤ} {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    expBranch k w ∈ strip k := by
  rw [mem_strip_iff, expBranch_def]
  have him : (Complex.log w + (2 * (k : ℝ) * Real.pi) * Complex.I).im =
      (Complex.log w).im + 2 * (k : ℝ) * Real.pi := by simp
  rw [him]
  have hlog_lt : (Complex.log w).im < Real.pi := by
    refine lt_of_le_of_ne (Complex.log_im_le_pi w) fun heq ↦ ?_
    have hne : w ≠ 0 := Complex.slitPlane_ne_zero hw
    have hexp : Complex.exp (Complex.log w) = w := Complex.exp_log hne
    have him0 : w.im = 0 := by
      rw [← hexp, Complex.exp_im, heq, Real.sin_pi, mul_zero]
    have hre0 : w.re ≤ 0 := by
      rw [← hexp, Complex.exp_re, heq, Real.cos_pi, mul_neg_one]
      exact neg_nonpos.mpr (Real.exp_pos _).le
    rw [Complex.mem_slitPlane_iff] at hw
    rcases hw with hgt | hne_im
    · linarith
    · exact hne_im him0
  push_cast
  constructor <;> linarith [Complex.neg_pi_lt_log_im w, hlog_lt]

lemma expBranch_exp_of_mem_strip_of_mem_slitPlane {k : ℤ} {z : ℂ} (hz : z ∈ strip k)
    (hexp : Complex.exp z ∈ Complex.slitPlane) :
    expBranch k (Complex.exp z) = z := by
  have hz' : expBranch k (Complex.exp z) ∈ strip k := expBranch_mem_strip hexp
  refine (exp_bijOn_strip k).injOn hz' hz ?_
  exact exp_expBranch hexp

/-- The $N$-step inverse branch $f_{c_0, \ldots, c_{N-1}}^{-N}$ of $\exp^{[N]}$ along itinerary
$\mathbf{c}$. -/
noncomputable def iterInvBranch (c : Itinerary) : ℕ → ℂ → ℂ
  | 0 => id
  | n + 1 => expBranch (c 0) ∘ iterInvBranch (shiftItinerary c) n

@[simp]
lemma iterInvBranch_zero (c : Itinerary) : iterInvBranch c 0 = id :=
  rfl

@[simp]
lemma iterInvBranch_succ (c : Itinerary) (n : ℕ) :
    iterInvBranch c (n + 1) = expBranch (c 0) ∘ iterInvBranch (shiftItinerary c) n :=
  rfl

private lemma iterInvBranch_mapsTo_slitPlaneAt_add (c : Itinerary) :
    ∀ n m : ℕ, Set.MapsTo (iterInvBranch c n)
      (slitPlaneAt (iterRealExp (m + n) 0)) (slitPlaneAt (iterRealExp m 0))
  | 0, m => fun _ hw ↦ by simpa using hw
  | n + 1, m => by
    intro w hw
    rw [iterInvBranch_succ, Function.comp_apply]
    have hw' : w ∈ slitPlaneAt (iterRealExp ((m + 1) + n) 0) := by
      rwa [show (m + 1) + n = m + (n + 1) by ring]
    exact expBranch_mapsTo_slitPlaneAt (c 0) m
      (iterInvBranch_mapsTo_slitPlaneAt_add (shiftItinerary c) n (m + 1) hw')

lemma iterInvBranch_mapsTo_slitPlaneAt (c : Itinerary) (n : ℕ) :
    Set.MapsTo (iterInvBranch c n) (slitPlaneAt (iterRealExp n 0)) (slitPlaneAt 0) := by
  simpa [iterRealExp_zero] using iterInvBranch_mapsTo_slitPlaneAt_add c n 0

lemma iterInvBranch_mapsTo_slitPlane (c : Itinerary) (n : ℕ) :
    Set.MapsTo (iterInvBranch c n) (slitPlaneAt (iterRealExp n 0)) Complex.slitPlane :=
  fun _ hw ↦ slitPlaneAt_subset_slitPlane le_rfl (iterInvBranch_mapsTo_slitPlaneAt c n hw)

theorem differentiableOn_iterInvBranch (c : Itinerary) (n : ℕ) :
    DifferentiableOn ℂ (iterInvBranch c (n + 1)) (slitPlaneAt (iterRealExp n 0)) := by
  induction n generalizing c with
  | zero =>
    intro w hw
    rw [iterRealExp_zero] at hw
    simpa [iterInvBranch_succ] using differentiableOn_expBranch (c 0) le_rfl w hw
  | succ n ih =>
    rw [iterInvBranch_succ]
    refine (differentiableOn_expBranch (c 0) le_rfl).comp ?_ ?_
    · exact (ih (shiftItinerary c)).mono (slitPlaneAt_antitone (iterRealExp_zero_strictMono
        (Nat.lt_succ_self n)).le)
    · exact iterInvBranch_mapsTo_slitPlaneAt (shiftItinerary c) (n + 1)

theorem iterExp_iterInvBranch (c : Itinerary) (n : ℕ) {w : ℂ}
    (hw : w ∈ slitPlaneAt (iterRealExp n 0)) :
    iterExp (n + 1) (iterInvBranch c (n + 1) w) = w := by
  induction n generalizing c w with
  | zero =>
    simp only [iterExp_succ, iterExp_zero, iterInvBranch_succ, Function.comp_apply]
    rw [iterRealExp_zero] at hw
    exact exp_expBranch (slitPlaneAt_subset_slitPlane le_rfl hw)
  | succ n ih =>
    have hslit : iterInvBranch (shiftItinerary c) (n + 1) w ∈ Complex.slitPlane :=
      iterInvBranch_mapsTo_slitPlane (shiftItinerary c) (n + 1) hw
    rw [iterInvBranch_succ, Function.comp_apply]
    have hexp1 : Complex.exp (expBranch (c 0) (iterInvBranch (shiftItinerary c) (n + 1) w)) =
        iterInvBranch (shiftItinerary c) (n + 1) w :=
      exp_expBranch hslit
    rw [iterExp_succ', hexp1]
    exact ih (shiftItinerary c) (slitPlaneAt_antitone (iterRealExp_zero_strictMono
      (Nat.lt_succ_self n)).le hw)

theorem injOn_iterInvBranch (c : Itinerary) (n : ℕ) :
    Set.InjOn (iterInvBranch c (n + 1)) (slitPlaneAt (iterRealExp n 0)) := by
  intro w₁ hw₁ w₂ hw₂ heq
  calc w₁ = iterExp (n + 1) (iterInvBranch c (n + 1) w₁) := (iterExp_iterInvBranch c n hw₁).symm
    _ = iterExp (n + 1) (iterInvBranch c (n + 1) w₂) := by rw [heq]
    _ = w₂ := iterExp_iterInvBranch c n hw₂

theorem iterInvBranch_iterExp (c : Itinerary) (n : ℕ) {z : ℂ}
    (hz : ∀ j ≤ n, iterExp j z ∈ strip (c j))
    (hw : iterExp (n + 1) z ∈ slitPlaneAt (iterRealExp n 0)) :
    iterInvBranch c (n + 1) (iterExp (n + 1) z) = z := by
  induction n generalizing c z with
  | zero =>
    simp only [iterExp_succ, iterExp_zero, iterInvBranch_succ, Function.comp_apply] at hw ⊢
    rw [iterRealExp_zero] at hw
    exact expBranch_exp_of_mem_strip_of_mem_slitPlane (hz 0 le_rfl)
      (slitPlaneAt_subset_slitPlane le_rfl hw)
  | succ n ih =>
    have hw_shift : iterExp (n + 1) (Complex.exp z) ∈ slitPlaneAt (iterRealExp n 0) := by
      rw [← iterExp_succ']
      exact slitPlaneAt_antitone (iterRealExp_zero_strictMono (Nat.lt_succ_self n)).le hw
    have ih_z : iterInvBranch (shiftItinerary c) (n + 1) (iterExp (n + 2) z) = Complex.exp z := by
      rw [iterExp_succ']
      refine ih (shiftItinerary c) (fun j hj ↦ ?_) hw_shift
      rw [shiftItinerary_apply, ← iterExp_succ']
      exact hz (j + 1) (by omega)
    rw [iterInvBranch_succ, Function.comp_apply, ih_z]
    have hstep := iterInvBranch_mapsTo_slitPlane (shiftItinerary c) (n + 1) hw
    rw [ih_z] at hstep
    exact expBranch_exp_of_mem_strip_of_mem_slitPlane (hz 0 (Nat.zero_le _)) hstep

lemma deriv_mul_deriv_eq_one_of_comp_eq_id {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : Differentiable ℂ f) (hg : DifferentiableOn ℂ g U)
    (hcomp : ∀ w ∈ U, f (g w) = w) {w : ℂ} (hw : w ∈ U) :
    deriv f (g w) * deriv g w = 1 := by
  have h1 : HasDerivAt f (deriv f (g w)) (g w) := (hf (g w)).hasDerivAt
  have h2 : HasDerivAt g (deriv g w) w := (hg w hw).differentiableAt (hU.mem_nhds hw) |>.hasDerivAt
  have h12 : HasDerivAt (f ∘ g) (deriv f (g w) * deriv g w) w := h1.comp w h2
  have hid : HasDerivAt (id : ℂ → ℂ) 1 w := hasDerivAt_id w
  have heq : (f ∘ g) =ᶠ[𝓝 w] id :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hw) hcomp
  exact (h12.congr_of_eventuallyEq heq.symm).unique hid

lemma deriv_iterInvBranch_eq (c : Itinerary) (n : ℕ) {w : ℂ}
    (hw : w ∈ slitPlaneAt (iterRealExp n 0)) :
    deriv (iterInvBranch c (n + 1)) w =
      (deriv (iterExp (n + 1)) (iterInvBranch c (n + 1) w))⁻¹ := by
  have hmul := deriv_mul_deriv_eq_one_of_comp_eq_id (isOpen_slitPlaneAt (iterRealExp n 0))
    (differentiable_iterExp (n + 1)) (differentiableOn_iterInvBranch c n)
    (fun _ hu ↦ iterExp_iterInvBranch c n hu) hw
  have hne : deriv (iterExp (n + 1)) (iterInvBranch c (n + 1) w) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hmul
  exact eq_inv_of_mul_eq_one_right hmul

/-! ### General Koebe Distortion Theorem on Open Disks -/

/-- **Koebe Distortion Theorem**: for any holomorphic injective function
$\varphi : B(a, r) \to \mathbb{C}$ ($r > 0$) and any $z \in B(a, r)$, with $\theta = |z - a| / r$,
$$\frac{1 - \theta}{(1 + \theta)^3} |\varphi'(a)| \le |\varphi'(z)| \le
\frac{1 + \theta}{(1 - \theta)^3} |\varphi'(a)|.$$ -/
theorem koebe_distortion_ball {φ : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hdiff : DifferentiableOn ℂ φ (Metric.ball a r))
    (hinj : Set.InjOn φ (Metric.ball a r)) {z : ℂ} (hz : z ∈ Metric.ball a r) :
    let θ := ‖z - a‖ / r
    (1 - θ) / (1 + θ) ^ 3 * ‖deriv φ a‖ ≤ ‖deriv φ z‖ ∧
      ‖deriv φ z‖ ≤ (1 + θ) / (1 - θ) ^ 3 * ‖deriv φ a‖ := by
  intro θ
  have ha_ball : a ∈ Metric.ball a r := Metric.mem_ball_self hr
  have hda_ne : deriv φ a ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hdiff Metric.isOpen_ball hinj ha_ball
  let c : ℂ := (r : ℂ) * deriv φ a
  have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hda_ne
  let g : ℂ → ℂ := fun w ↦ (φ (a + (r : ℂ) * w) - φ a) / c
  have hmaps : Set.MapsTo (fun w : ℂ ↦ a + (r : ℂ) * w) (Metric.ball 0 1) (Metric.ball a r) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact (mul_lt_iff_lt_one_right hr).mpr hw
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ a + (r : ℂ) * u) w :=
      (differentiableAt_id.const_mul (r : ℂ)).const_add a
    have h2 : DifferentiableAt ℂ φ (a + (r : ℂ) * w) :=
      (hdiff (a + (r : ℂ) * w) (hmaps hw)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hmaps hw))
    exact (((h2.comp w h1).sub_const (φ a)).div_const c).differentiableWithinAt
  have hg_inj : Set.InjOn g (Metric.ball 0 1) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hsub : φ (a + (r : ℂ) * w₁) = φ (a + (r : ℂ) * w₂) := by
      have := congrArg (fun u ↦ u * c + φ a) heq
      simpa [g, div_mul_cancel₀ _ hc_ne] using this
    have hin := hinj (hmaps hw₁) (hmaps hw₂) hsub
    have hmul : (r : ℂ) * w₁ = (r : ℂ) * w₂ := add_left_cancel hin
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') hmul
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      deriv g w = deriv φ (a + (r : ℂ) * w) / deriv φ a := by
    intro w hw
    have h1 : HasDerivAt (fun u : ℂ ↦ a + (r : ℂ) * u) (r : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (r : ℂ) |>.const_add a
    have h2 : HasDerivAt φ (deriv φ (a + (r : ℂ) * w)) (a + (r : ℂ) * w) :=
      ((hdiff (a + (r : ℂ) * w) (hmaps hw)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hmaps hw))).hasDerivAt
    have h3 : HasDerivAt g ((deriv φ (a + (r : ℂ) * w) * (r : ℂ)) / c) w :=
      ((h2.comp w h1).sub_const (φ a)).div_const c
    rw [h3.deriv]
    dsimp [c]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp [hrC, hda_ne]
  have hg_deriv_zero : deriv g 0 = 1 := by
    rw [hg_deriv 0 (Metric.mem_ball_self zero_lt_one)]
    simp [hda_ne]
  have hsch : Complex.IsSchlicht g :=
    Complex.isSchlicht_iff.mpr ⟨hg_diff, hg_inj, hg_zero, hg_deriv_zero⟩
  let w : ℂ := (z - a) / (r : ℂ)
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (div_lt_one hr).mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  have hw_norm : ‖w‖ = θ := by
    dsimp [w, θ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hk := Complex.norm_deriv_bounds_of_isSchlicht hsch hw_ball
  rw [hw_norm, hg_deriv w hw_ball,
    show a + (r : ℂ) * w = z by
      dsimp [w]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      field_simp [hrC]
      ring,
    norm_div] at hk
  have hda_pos : 0 < ‖deriv φ a‖ := norm_pos_iff.mpr hda_ne
  constructor
  · exact (le_div_iff₀ hda_pos).mp hk.1
  · exact (div_le_iff₀ hda_pos).mp hk.2

end Papers.arxiv_2608_16445
