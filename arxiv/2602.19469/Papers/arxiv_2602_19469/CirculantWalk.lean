module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Circulant Random Walks on $\mathbb{Z}_q^d$

Formalizes discrete-space circulant random walks from Section 2 (`pcirc`, `spectral:77`, and
the spectral-truncation Remark and Example) of Robert Griffiths and Shuhei Mano,
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`.

## Main declarations

- `rootOfUnity`, `rootOfUnityPow`: the principal $q$-th root of unity $\theta_1 = e^{2\pi i / q}$
  and character powers $\theta_r = \theta_1^{r.\mathrm{val}}$ on `ZMod q`.
- `innerZMod`: the bilinear pairing $x \cdot r = \sum_{k=1}^d x_k r_k \in \mathrm{ZMod}\ q$.
- `circulantKernel`, `circulantMatrix`, `charFuncZMod`: the circulant transition operator
  $P_{xy} = q^{-d} \sum_{r \in \mathbb{Z}_q^d} \rho_r \theta_1^{(x-y)\cdot r}$ and discrete
  characteristic function $\hat{p}(r) = \sum_v p(v) \theta_1^{v \cdot r}$.
- `circulantKernel_isStochastic_iff`, `circulantKernel_eigenvector`,
  `circulantKernel_uniform_stationary`, `circulantKernel_symm_iff_real`,
  `circulantMatrix_pow`: Proposition `pcirc` characterizing row-stochastic circulant transition
  matrices via `ProbabilityTheory.IsProbDist` and `ProbabilityTheory.IsStochasticMatrix`, their
  eigenvectors, uniform stationarity, reversibility equivalence, and matrix powers.
- `truncated_coord_charFunc_eq_zero`, `truncated_coord_charFunc_eq`, `circulantKernel_trunc_one`,
  `circulantKernel_trunc_two`: spectral truncation for $c$ non-uniform coordinates
  (`GaussianCircle21SPARevision.tex:247-269`).

## Source correspondence

- `GaussianCircle21SPARevision.tex` Section 2 lines 197–270 (`\label{pcirc}`,
  `\label{spectral:77}` at lines 236–246, and spectral-truncation Remark/Example at lines
  247–269; v1 labels `truncated:0`/`01`/`02` are absent in v2).

## Formalization notes

- Line 239 writes $r \in \mathcal{V}_q$ in place of $r \in \mathcal{V}_{q,d}$.
- Lines 259 and 265 (spectral-truncation Example, lines 256–269) overcount the subset factor
  $\frac{1}{d}$ and $\frac{2}{d(d-1)}$ over ordered pairs; formalized with exact support
  decompositions.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators Matrix

public section

/-- The principal $q$-th root of unity $\theta_1 = \exp(2\pi i / q) \in \mathbb{C}$. -/
noncomputable def rootOfUnity (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

lemma rootOfUnity_def (q : ℕ) :
    rootOfUnity q = Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) := (rfl)

/-- The $r$-th power $\theta_r = \theta_1^{r.\mathrm{val}}$ for $r \in \mathrm{ZMod}\ q$. -/
noncomputable def rootOfUnityPow (q : ℕ) (r : ZMod q) : ℂ :=
  rootOfUnity q ^ r.val

lemma rootOfUnityPow_def (q : ℕ) (r : ZMod q) :
    rootOfUnityPow q r = rootOfUnity q ^ r.val := (rfl)

lemma rootOfUnity_pow_eq_one (q : ℕ) [NeZero q] :
    rootOfUnity q ^ q = 1 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [rootOfUnity_def, ← Complex.exp_nat_mul]
  have hmul : (q : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hq]
  rw [hmul, Complex.exp_two_pi_mul_I]

lemma isPrimitiveRoot_rootOfUnity (q : ℕ) [NeZero q] :
    IsPrimitiveRoot (rootOfUnity q) q := by
  rw [rootOfUnity_def]
  exact Complex.isPrimitiveRoot_exp q (NeZero.ne q)

@[simp]
lemma rootOfUnityPow_zero (q : ℕ) : rootOfUnityPow q 0 = 1 := by
  simp [rootOfUnityPow_def]

lemma rootOfUnityPow_one {q : ℕ} (hq : 1 < q) : rootOfUnityPow q 1 = rootOfUnity q := by
  rw [rootOfUnityPow_def, ZMod.val_one'' (Nat.ne_of_gt hq)]
  simp

lemma rootOfUnityPow_add {q : ℕ} [NeZero q] (a b : ZMod q) :
    rootOfUnityPow q (a + b) = rootOfUnityPow q a * rootOfUnityPow q b := by
  simp only [rootOfUnityPow_def, ZMod.val_add]
  have hmod := Nat.div_add_mod (a.val + b.val) q
  have hpow : rootOfUnity q ^ (q * ((a.val + b.val) / q) + (a.val + b.val) % q) =
      rootOfUnity q ^ (a.val + b.val) := by
    rw [hmod]
  rw [← pow_add, ← hpow, pow_add, pow_mul, rootOfUnity_pow_eq_one, one_pow, one_mul]

lemma norm_rootOfUnity (q : ℕ) : ‖rootOfUnity q‖ = 1 := by
  rw [rootOfUnity_def]
  have hre : (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)).re = 0 := by
    have : (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)) =
        ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this]
    simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

lemma norm_rootOfUnityPow (q : ℕ) (a : ZMod q) : ‖rootOfUnityPow q a‖ = 1 := by
  rw [rootOfUnityPow_def, norm_pow, norm_rootOfUnity, one_pow]

lemma rootOfUnityPow_neg {q : ℕ} [NeZero q] (a : ZMod q) :
    rootOfUnityPow q (-a) = star (rootOfUnityPow q a) := by
  have hnorm_pow : ‖rootOfUnityPow q a‖ = 1 := norm_rootOfUnityPow q a
  have hmul : rootOfUnityPow q a * rootOfUnityPow q (-a) = 1 := by
    rw [← rootOfUnityPow_add, add_neg_cancel, rootOfUnityPow_zero]
  have hstar : rootOfUnityPow q a * star (rootOfUnityPow q a) = 1 := by
    change rootOfUnityPow q a * starRingEnd ℂ (rootOfUnityPow q a) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_pow]
    norm_num
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hnorm_pow]; norm_num)) (hmul.trans hstar.symm)

lemma rootOfUnityPow_sub {q : ℕ} [NeZero q] (a b : ZMod q) :
    rootOfUnityPow q (a - b) = rootOfUnityPow q a * star (rootOfUnityPow q b) := by
  rw [sub_eq_add_neg, rootOfUnityPow_add, rootOfUnityPow_neg]

lemma rootOfUnityPow_ne_one {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    rootOfUnityPow q a ≠ 1 := by
  have hprim := isPrimitiveRoot_rootOfUnity q
  have hpos : a.val ≠ 0 := fun h ↦ ha ((ZMod.val_eq_zero a).mp h)
  exact hprim.pow_ne_one_of_pos_of_lt hpos (ZMod.val_lt a)

lemma sum_rootOfUnityPow_mul_eq_ite {q : ℕ} [NeZero q] (a : ZMod q) :
    ∑ j : ZMod q, rootOfUnityPow q (a * j) = if a = 0 then (q : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [ZMod.card]
  · set S := ∑ j : ZMod q, rootOfUnityPow q (a * j)
    have hshift : rootOfUnityPow q a * S = S := by
      calc rootOfUnityPow q a * S
          = ∑ j : ZMod q, rootOfUnityPow q a * rootOfUnityPow q (a * j) := by
              rw [Finset.mul_sum]
        _ = ∑ j : ZMod q, rootOfUnityPow q (a * (j + 1)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mul_add, mul_one, add_comm, rootOfUnityPow_add]
        _ = S := Equiv.sum_comp (Equiv.addRight (1 : ZMod q))
              (fun j ↦ rootOfUnityPow q (a * j))
    have hne : rootOfUnityPow q a - 1 ≠ 0 := sub_ne_zero.mpr (rootOfUnityPow_ne_one ha)
    have hzero : (rootOfUnityPow q a - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left hne

/-- The coordinate-wise inner product $x \cdot r = \sum_{k=1}^d x_k r_k \in \mathrm{ZMod}\ q$. -/
def innerZMod {q d : ℕ} (x r : Fin d → ZMod q) : ZMod q :=
  ∑ k : Fin d, x k * r k

lemma innerZMod_def {q d : ℕ} (x r : Fin d → ZMod q) :
    innerZMod x r = ∑ k : Fin d, x k * r k := (rfl)

@[simp]
lemma innerZMod_zero_left {q d : ℕ} (r : Fin d → ZMod q) :
    innerZMod (0 : Fin d → ZMod q) r = 0 := by
  simp [innerZMod_def]

@[simp]
lemma innerZMod_zero_right {q d : ℕ} (x : Fin d → ZMod q) :
    innerZMod x (0 : Fin d → ZMod q) = 0 := by
  simp [innerZMod_def]

lemma innerZMod_add_left {q d : ℕ} (x y r : Fin d → ZMod q) :
    innerZMod (x + y) r = innerZMod x r + innerZMod y r := by
  simp [innerZMod_def, add_mul, Finset.sum_add_distrib]

lemma innerZMod_add_right {q d : ℕ} (x r s : Fin d → ZMod q) :
    innerZMod x (r + s) = innerZMod x r + innerZMod x s := by
  simp [innerZMod_def, mul_add, Finset.sum_add_distrib]

lemma innerZMod_neg_left {q d : ℕ} (x r : Fin d → ZMod q) :
    innerZMod (-x) r = -innerZMod x r := by
  simp [innerZMod_def, Finset.sum_neg_distrib]

lemma innerZMod_neg_right {q d : ℕ} (x r : Fin d → ZMod q) :
    innerZMod x (-r) = -innerZMod x r := by
  simp [innerZMod_def, Finset.sum_neg_distrib]

lemma innerZMod_sub_left {q d : ℕ} (x y r : Fin d → ZMod q) :
    innerZMod (x - y) r = innerZMod x r - innerZMod y r := by
  rw [sub_eq_add_neg, innerZMod_add_left, innerZMod_neg_left, ← sub_eq_add_neg]

lemma innerZMod_comm {q d : ℕ} (x r : Fin d → ZMod q) :
    innerZMod x r = innerZMod r x := by
  simp [innerZMod_def, mul_comm]

/-- The nonzero-entry count vector $l[k] = |\{i \in \mathrm{Fin}\ d : r_i = k\}|$ for nonzero
frequencies $k \in \mathbb{Z}_q \setminus \{0\}$ (`GaussianCircle21SPARevision.tex:322`). -/
def nonzeroCounts {q d : ℕ} (r : Fin d → ZMod q) : {k : ZMod q // k ≠ 0} → ℕ :=
  fun k ↦ (Finset.univ.filter fun i : Fin d ↦ r i = k.1).card

lemma nonzeroCounts_def {q d : ℕ} (r : Fin d → ZMod q) :
    nonzeroCounts r = fun k ↦ (Finset.univ.filter fun i : Fin d ↦ r i = k.1).card := (rfl)

lemma nonzeroCounts_apply {q d : ℕ} (r : Fin d → ZMod q) (k : {k : ZMod q // k ≠ 0}) :
    nonzeroCounts r k = (Finset.univ.filter fun i : Fin d ↦ r i = k.1).card :=
  congrFun (nonzeroCounts_def r) k

lemma rootOfUnityPow_innerZMod_eq_prod {q d : ℕ} [NeZero q] (x r : Fin d → ZMod q) :
    rootOfUnityPow q (innerZMod x r) = ∏ k : Fin d, rootOfUnityPow q (x k * r k) := by
  rw [innerZMod_def]
  induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons, rootOfUnityPow_add, ih]

lemma sum_rootOfUnity_inner_eq_ite {q d : ℕ} [NeZero q] (x : Fin d → ZMod q) :
    ∑ r : Fin d → ZMod q, rootOfUnityPow q (innerZMod x r) =
      if x = 0 then (q : ℂ) ^ d else 0 := by
  have hprod : ∑ r : Fin d → ZMod q, rootOfUnityPow q (innerZMod x r) =
      ∏ k : Fin d, ∑ z : ZMod q, rootOfUnityPow q (x k * z) := by
    simp_rw [rootOfUnityPow_innerZMod_eq_prod]
    exact (Fintype.prod_sum (fun (k : Fin d) (z : ZMod q) ↦ rootOfUnityPow q (x k * z))).symm
  rw [hprod]
  simp_rw [sum_rootOfUnityPow_mul_eq_ite]
  split_ifs with hx
  · subst hx
    simp
  · have hne : ∃ k : Fin d, x k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨k, hk⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Circulant kernel $P_{xy} = q^{-d} \sum_{r \in \mathbb{Z}_q^d} \rho_r \theta_1^{(x-y)\cdot r}$
from `\label{spectral:77}` (`GaussianCircle21SPARevision.tex:239-241`). -/
noncomputable def circulantKernel {q d : ℕ} [NeZero q] (ρ : (Fin d → ZMod q) → ℂ)
    (x y : Fin d → ZMod q) : ℂ :=
  (1 / (q : ℂ) ^ d) * ∑ r : Fin d → ZMod q, ρ r * rootOfUnityPow q (innerZMod (x - y) r)

lemma circulantKernel_def {q d : ℕ} [NeZero q] (ρ : (Fin d → ZMod q) → ℂ) (x y : Fin d → ZMod q) :
    circulantKernel ρ x y =
      (1 / (q : ℂ) ^ d) * ∑ r : Fin d → ZMod q, ρ r * rootOfUnityPow q (innerZMod (x - y) r) :=
  (rfl)

/-- The circulant matrix associated with eigenvalue sequence `ρ` on $\mathbb{Z}_q^d$. -/
noncomputable def circulantMatrix {q d : ℕ} [NeZero q] (ρ : (Fin d → ZMod q) → ℂ) :
    Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℂ :=
  Matrix.of (circulantKernel ρ)

lemma circulantMatrix_apply {q d : ℕ} [NeZero q] (ρ : (Fin d → ZMod q) → ℂ)
    (x y : Fin d → ZMod q) :
    circulantMatrix ρ x y = circulantKernel ρ x y := (rfl)

/-- The discrete characteristic function $\hat{p}(r) = \sum_{v \in \mathbb{Z}_q^d} p(v)
\theta_1^{v \cdot r}$. -/
noncomputable def charFuncZMod {q d : ℕ} [NeZero q] (p : (Fin d → ZMod q) → ℝ)
    (r : Fin d → ZMod q) : ℂ :=
  ∑ v : Fin d → ZMod q, (p v : ℂ) * rootOfUnityPow q (innerZMod v r)

lemma charFuncZMod_def {q d : ℕ} [NeZero q] (p : (Fin d → ZMod q) → ℝ) (r : Fin d → ZMod q) :
    charFuncZMod p r = ∑ v : Fin d → ZMod q, (p v : ℂ) * rootOfUnityPow q (innerZMod v r) :=
  (rfl)

lemma circulantKernel_of_charFuncZMod {q d : ℕ} [NeZero q]
    (p : (Fin d → ZMod q) → ℝ) (x y : Fin d → ZMod q) :
    circulantKernel (charFuncZMod p) x y = (p (y - x) : ℂ) := by
  have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [circulantKernel_def]
  have hsum : ∑ r : Fin d → ZMod q, charFuncZMod p r * rootOfUnityPow q (innerZMod (x - y) r) =
      ∑ v : Fin d → ZMod q, (p v : ℂ) *
        ∑ r : Fin d → ZMod q, rootOfUnityPow q (innerZMod (v + (x - y)) r) := by
    simp_rw [charFuncZMod_def, Finset.sum_mul, mul_assoc, ← rootOfUnityPow_add,
      ← innerZMod_add_left]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hsum]
  simp_rw [sum_rootOfUnity_inner_eq_ite]
  have huniq : ∑ v : Fin d → ZMod q, (p v : ℂ) * (if v + (x - y) = 0 then (q : ℂ) ^ d else 0) =
      (p (y - x) : ℂ) * (q : ℂ) ^ d := by
    rw [Finset.sum_eq_single (y - x)]
    · have hyx : y - x + (x - y) = 0 := by abel
      simp [hyx]
    · intro v _ hv
      have hne : v + (x - y) ≠ 0 := by
        intro h
        apply hv
        calc v = v + (x - y) + (y - x) := by abel
          _ = 0 + (y - x) := by rw [h]
          _ = y - x := zero_add _
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [huniq]
  field_simp [hq]

lemma charFuncZMod_of_circulantKernel {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℂ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP : ∀ x y, circulantKernel ρ x y = (P x y : ℂ)) (r : Fin d → ZMod q) :
    ρ r = charFuncZMod (fun v ↦ P 0 v) r := by
  have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [charFuncZMod_def]
  have hstep : ∀ v : Fin d → ZMod q,
      (P 0 v : ℂ) * rootOfUnityPow q (innerZMod v r) =
        (1 / (q : ℂ) ^ d) * ∑ s : Fin d → ZMod q,
          ρ s * rootOfUnityPow q (innerZMod v (r - s)) := by
    intro v
    rw [← hP 0 v, circulantKernel_def]
    have h0v : (0 : Fin d → ZMod q) - v = -v := zero_sub v
    rw [h0v]
    calc ((1 / (q : ℂ) ^ d) * ∑ s : Fin d → ZMod q, ρ s * rootOfUnityPow q (innerZMod (-v) s)) *
          rootOfUnityPow q (innerZMod v r)
        = (1 / (q : ℂ) ^ d) * ∑ s : Fin d → ZMod q,
            ρ s * (rootOfUnityPow q (innerZMod (-v) s) * rootOfUnityPow q (innerZMod v r)) := by
          rw [mul_assoc, Finset.sum_mul]
          refine congrArg ((1 / (q : ℂ) ^ d) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
          ring
      _ = (1 / (q : ℂ) ^ d) * ∑ s : Fin d → ZMod q,
            ρ s * rootOfUnityPow q (innerZMod v (r - s)) := by
          refine congrArg ((1 / (q : ℂ) ^ d) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
          rw [← rootOfUnityPow_add, innerZMod_neg_left, ← innerZMod_neg_right,
            ← innerZMod_add_right, sub_eq_add_neg, add_comm r]
  simp_rw [hstep, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∑ s : Fin d → ZMod q, ∑ v : Fin d → ZMod q,
      ρ s * rootOfUnityPow q (innerZMod v (r - s)) =
      ∑ s : Fin d → ZMod q, ρ s * (if r - s = 0 then (q : ℂ) ^ d else 0) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum]
    simp_rw [innerZMod_comm _ (r - s)]
    rw [sum_rootOfUnity_inner_eq_ite]
  rw [hinner, Finset.sum_eq_single r]
  · simp only [sub_self, ↓reduceIte]
    field_simp [hq]
  · intro s _ hs
    have hne : r - s ≠ 0 := sub_ne_zero.mpr hs.symm
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Proposition `pcirc` (`GaussianCircle21SPARevision.tex:236-246`)**: the circulant matrix
$P_{xy} = q^{-d} \sum_{r \in \mathbb{Z}_q^d} \rho_r \theta_1^{(x-y)\cdot r}$ defines a non-negative
stochastic transition matrix if and only if $\rho_r = \mathbb{E}[\theta_1^{V \cdot r}]$ for some
probability distribution $p$ on $\mathbb{Z}_q^d$. -/
theorem circulantKernel_isStochastic_iff {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℂ) :
    (∃ P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ,
        ProbabilityTheory.IsStochasticMatrix P ∧ ∀ x y, circulantKernel ρ x y = (P x y : ℂ)) ↔
      ∃ p : (Fin d → ZMod q) → ℝ,
        ProbabilityTheory.IsProbDist p ∧ ∀ r, ρ r = charFuncZMod p r := by
  constructor
  · rintro ⟨P, hP_stoch, hP_eq⟩
    rw [ProbabilityTheory.isStochasticMatrix_iff] at hP_stoch
    refine ⟨fun v ↦ P 0 v, ?_, fun r ↦ ?_⟩
    · rw [ProbabilityTheory.isProbDist_iff]
      exact ⟨fun v ↦ hP_stoch.1 0 v, hP_stoch.2 0⟩
    · exact charFuncZMod_of_circulantKernel ρ P hP_eq r
  · rintro ⟨p, hp_pmf, hρ_eq⟩
    rw [ProbabilityTheory.isProbDist_iff] at hp_pmf
    have hρ_fun : ρ = charFuncZMod p := funext hρ_eq
    refine ⟨Matrix.of (fun x y ↦ p (y - x)), ?_, fun x y ↦ ?_⟩
    · rw [ProbabilityTheory.isStochasticMatrix_iff]
      refine ⟨fun x y ↦ hp_pmf.1 (y - x), fun x ↦ ?_⟩
      calc ∑ y : Fin d → ZMod q, (Matrix.of (fun a b ↦ p (b - a))) x y
          = ∑ y : Fin d → ZMod q, p (y - x) := rfl
        _ = ∑ v : Fin d → ZMod q, p v := Equiv.sum_comp (Equiv.subRight x) p
        _ = 1 := hp_pmf.2
    · rw [Matrix.of_apply, hρ_fun, circulantKernel_of_charFuncZMod]

/-- Every character $x \mapsto \theta_1^{x \cdot r}$ is an eigenvector of `circulantKernel ρ`
with eigenvalue `ρ r` (`GaussianCircle21SPARevision.tex:224-232`). -/
theorem circulantKernel_eigenvector {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℂ) (r x : Fin d → ZMod q) :
    ∑ y : Fin d → ZMod q, circulantKernel ρ x y * rootOfUnityPow q (innerZMod y r) =
      ρ r * rootOfUnityPow q (innerZMod x r) := by
  have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  simp_rw [circulantKernel_def, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hterm : ∀ s : Fin d → ZMod q,
      ∑ y : Fin d → ZMod q, ρ s *
        rootOfUnityPow q (innerZMod (x - y) s) * rootOfUnityPow q (innerZMod y r) =
      ρ s * rootOfUnityPow q (innerZMod x s) *
        ∑ y : Fin d → ZMod q, rootOfUnityPow q (innerZMod y (r - s)) := by
    intro s
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hpow : rootOfUnityPow q (innerZMod (x - y) s) * rootOfUnityPow q (innerZMod y r) =
        rootOfUnityPow q (innerZMod x s) * rootOfUnityPow q (innerZMod y (r - s)) := by
      rw [← rootOfUnityPow_add, ← rootOfUnityPow_add]
      congr 1
      rw [innerZMod_sub_left, innerZMod_comm y (r - s), innerZMod_sub_left, innerZMod_comm s y,
        innerZMod_comm r y]
      ring
    rw [mul_assoc, hpow, ← mul_assoc]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s]
  have hite : ∀ s : Fin d → ZMod q,
      ∑ y : Fin d → ZMod q, rootOfUnityPow q (innerZMod y (r - s)) =
        if r - s = 0 then (q : ℂ) ^ d else 0 := by
    intro s
    simp_rw [innerZMod_comm _ (r - s)]
    exact sum_rootOfUnity_inner_eq_ite (r - s)
  simp_rw [hite]
  rw [Finset.sum_eq_single r]
  · simp only [sub_self, ↓reduceIte]
    field_simp [hq]
  · intro s _ hs
    have hne : r - s ≠ 0 := sub_ne_zero.mpr hs.symm
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The uniform distribution $u(x) = q^{-d}$ is stationary for any circulant transition matrix
(Proposition `pcirc`, `GaussianCircle21SPARevision.tex:245`). -/
theorem circulantKernel_uniform_stationary {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℂ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_stoch : ProbabilityTheory.IsStochasticMatrix P)
    (hP_eq : ∀ x y, circulantKernel ρ x y = (P x y : ℂ)) :
    ProbabilityTheory.IsStationaryMeasure P (fun _ : Fin d → ZMod q ↦ 1 / (q : ℝ) ^ d) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff] at hP_stoch
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  ext y
  change ∑ x : Fin d → ZMod q, (1 / (q : ℝ) ^ d) * P x y = 1 / (q : ℝ) ^ d
  have hshift : ∀ x : Fin d → ZMod q, P x y = P 0 (y - x) := by
    intro x
    have h1 := hP_eq x y
    have h2 := hP_eq 0 (y - x)
    have hsub : (0 : Fin d → ZMod q) - (y - x) = x - y := by abel
    rw [circulantKernel_def, hsub, ← circulantKernel_def, h1] at h2
    exact Complex.ofReal_injective h2
  have hrew : ∑ x : Fin d → ZMod q, (1 / (q : ℝ) ^ d) * P x y =
      (1 / (q : ℝ) ^ d) * ∑ x : Fin d → ZMod q, P 0 (y - x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hshift x]
  rw [hrew]
  have hsum : ∑ x : Fin d → ZMod q, P 0 (y - x) = 1 := by
    calc ∑ x : Fin d → ZMod q, P 0 (y - x)
        = ∑ v : Fin d → ZMod q, P 0 v := Equiv.sum_comp (Equiv.subLeft y) (fun v ↦ P 0 v)
      _ = 1 := hP_stoch.2 0
  rw [hsum, mul_one]

/-- Symmetry $P_{xy} = P_{yx}$ of a circulant kernel is equivalent to $\rho_r = \rho_{-r}$. -/
theorem circulantKernel_symm_iff {q d : ℕ} [NeZero q] (ρ : (Fin d → ZMod q) → ℂ) :
    (∀ x y, circulantKernel ρ x y = circulantKernel ρ y x) ↔ ∀ r, ρ r = ρ (-r) := by
  have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  constructor
  · intro hsymm r
    have hneg : ∀ x : Fin d → ZMod q,
        ∑ s : Fin d → ZMod q, ρ s * rootOfUnityPow q (innerZMod (-x) s) =
          ∑ s : Fin d → ZMod q, ρ (-s) * rootOfUnityPow q (innerZMod x s) := by
      intro x
      refine (Equiv.sum_comp (Equiv.neg (Fin d → ZMod q))
        (fun s ↦ ρ s * rootOfUnityPow q (innerZMod (-x) s))).symm.trans ?_
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Equiv.neg_apply, innerZMod_neg_left, innerZMod_neg_right, neg_neg]
    have hfourier : ∀ x : Fin d → ZMod q,
        ∑ s : Fin d → ZMod q, (ρ s - ρ (-s)) * rootOfUnityPow q (innerZMod x s) = 0 := by
      intro x
      have hx := sub_eq_zero.mpr (hsymm x 0)
      rw [circulantKernel_def, circulantKernel_def, sub_zero, zero_sub, hneg x, ← mul_sub,
        ← Finset.sum_sub_distrib] at hx
      have hsumx := (mul_eq_zero.mp hx).resolve_left (div_ne_zero one_ne_zero hq)
      simpa [sub_mul] using hsumx
    have htot : ∑ x : Fin d → ZMod q,
        (∑ s : Fin d → ZMod q, (ρ s - ρ (-s)) * rootOfUnityPow q (innerZMod x s)) *
          rootOfUnityPow q (innerZMod (-r) x) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hfourier x, zero_mul]
    have htot1 : ∑ x : Fin d → ZMod q, ∑ s : Fin d → ZMod q,
        (ρ s - ρ (-s)) * rootOfUnityPow q (innerZMod x (s + -r)) = 0 := by
      refine Eq.trans ?_ htot
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_assoc, ← rootOfUnityPow_add, innerZMod_comm x (s + -r), innerZMod_add_left,
        innerZMod_comm s x]
    rw [Finset.sum_comm] at htot1
    have hite : ∀ s : Fin d → ZMod q,
        ∑ x : Fin d → ZMod q, rootOfUnityPow q (innerZMod x (s + -r)) =
          if s + -r = 0 then (q : ℂ) ^ d else 0 := by
      intro s
      simp_rw [innerZMod_comm _ (s + -r)]
      exact sum_rootOfUnity_inner_eq_ite (s + -r)
    have hpull : ∑ x : Fin d → ZMod q, ∑ y : Fin d → ZMod q,
        (ρ x - ρ (-x)) * rootOfUnityPow q (innerZMod y (x + -r)) =
        ∑ x : Fin d → ZMod q, (ρ x - ρ (-x)) *
          ∑ y : Fin d → ZMod q, rootOfUnityPow q (innerZMod y (x + -r)) :=
      Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hpull] at htot1
    simp_rw [hite] at htot1
    rw [Finset.sum_eq_single r] at htot1
    · simp only [add_neg_cancel, ↓reduceIte, mul_eq_zero, hq, or_false] at htot1
      exact sub_eq_zero.mp htot1
    · intro s _ hs
      have hne : s + -r ≠ 0 := by
        intro h
        apply hs
        calc s = s + -r + r := by abel
          _ = 0 + r := by rw [h]
          _ = r := zero_add r
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro hρ x y
    rw [circulantKernel_def, circulantKernel_def]
    refine congrArg ((1 / (q : ℂ) ^ d) * ·) ?_
    refine (Equiv.sum_comp (Equiv.neg (Fin d → ZMod q))
      (fun r ↦ ρ r * rootOfUnityPow q (innerZMod (x - y) r))).symm.trans ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Equiv.neg_apply]
    rw [← hρ r, innerZMod_neg_right, ← innerZMod_neg_left, neg_sub]

/-- For a real-valued circulant transition matrix, symmetry $P_{xy} = P_{yx}$ is equivalent to
reality of all eigenvalues $\rho_r \in \mathbb{R}$ (`GaussianCircle21SPARevision.tex:954-956`). -/
theorem circulantKernel_symm_iff_real {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℂ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_eq : ∀ x y, circulantKernel ρ x y = (P x y : ℂ)) :
    (∀ x y, P x y = P y x) ↔ ∀ r, (ρ r).im = 0 := by
  have hstar : ∀ r, ρ (-r) = star (ρ r) := by
    intro r
    rw [charFuncZMod_of_circulantKernel ρ P hP_eq (-r),
      charFuncZMod_of_circulantKernel ρ P hP_eq r, charFuncZMod_def, charFuncZMod_def, star_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, innerZMod_neg_right, rootOfUnityPow_neg,
      Complex.star_def, mul_comm]
  have hsymm : (∀ x y, P x y = P y x) ↔ ∀ r, ρ r = ρ (-r) := by
    rw [← circulantKernel_symm_iff]
    constructor
    · intro h x y
      rw [hP_eq x y, hP_eq y x, h x y]
    · intro h x y
      exact Complex.ofReal_injective (by rw [← hP_eq x y, ← hP_eq y x, h x y])
  rw [hsymm]
  refine forall_congr' fun r ↦ ?_
  rw [hstar r, Complex.star_def, eq_comm, Complex.conj_eq_iff_im]

/-- Matrix powers of a real circulant transition matrix correspond to powers of the eigenvalues
`ρ r ^ t` (`GaussianCircle21SPARevision.tex:210-213`). -/
lemma circulantMatrix_pow {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℂ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP : ∀ x y, circulantKernel ρ x y = (P x y : ℂ)) (t : ℕ) (x y : Fin d → ZMod q) :
    ((P ^ t) x y : ℂ) = circulantKernel (fun r ↦ ρ r ^ t) x y := by
  have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  induction t generalizing x y with
  | zero =>
      simp only [pow_zero, Matrix.one_apply, circulantKernel_def, one_mul]
      rw [@sum_rootOfUnity_inner_eq_ite q d _]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, sub_self, Complex.ofReal_one]
        field_simp [hq]
      · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
        simp [hxy, hne]
  | succ t ih =>
      rw [pow_succ', Matrix.mul_apply, Complex.ofReal_sum]
      simp_rw [Complex.ofReal_mul, ← hP, ih, circulantKernel_def]
      have h1 : ∀ z : Fin d → ZMod q,
          ((1 / (q : ℂ) ^ d) * ∑ r, ρ r * rootOfUnityPow q (innerZMod (x - z) r)) *
            ((1 / (q : ℂ) ^ d) * ∑ s, ρ s ^ t * rootOfUnityPow q (innerZMod (z - y) s)) =
          (1 / (q : ℂ) ^ d) * (1 / (q : ℂ) ^ d) *
            ∑ r, ∑ s, ρ r * ρ s ^ t *
              (rootOfUnityPow q (innerZMod (x - z) r) *
                rootOfUnityPow q (innerZMod (z - y) s)) := by
        intro z
        calc ((1 / (q : ℂ) ^ d) * ∑ r, ρ r * rootOfUnityPow q (innerZMod (x - z) r)) *
              ((1 / (q : ℂ) ^ d) * ∑ s, ρ s ^ t * rootOfUnityPow q (innerZMod (z - y) s))
            = (1 / (q : ℂ) ^ d) * (1 / (q : ℂ) ^ d) *
                ((∑ r, ρ r * rootOfUnityPow q (innerZMod (x - z) r)) *
                  (∑ s, ρ s ^ t * rootOfUnityPow q (innerZMod (z - y) s))) := by ring
          _ = (1 / (q : ℂ) ^ d) * (1 / (q : ℂ) ^ d) *
                ∑ r, ∑ s, ρ r * ρ s ^ t *
                  (rootOfUnityPow q (innerZMod (x - z) r) *
                    rootOfUnityPow q (innerZMod (z - y) s)) := by
              rw [Finset.sum_mul]
              refine congrArg ((1 / (q : ℂ) ^ d) * (1 / (q : ℂ) ^ d) * ·)
                (Finset.sum_congr rfl fun r _ ↦ ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              ring
      simp_rw [h1, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : ∑ r : Fin d → ZMod q, ∑ z : Fin d → ZMod q, ∑ s : Fin d → ZMod q,
          ρ r * ρ s ^ t *
            (rootOfUnityPow q (innerZMod (x - z) r) *
              rootOfUnityPow q (innerZMod (z - y) s)) =
          ∑ r : Fin d → ZMod q, ∑ s : Fin d → ZMod q,
            ρ r * ρ s ^ t * rootOfUnityPow q (innerZMod x r - innerZMod y s) *
              ∑ z : Fin d → ZMod q, rootOfUnityPow q (innerZMod z (s - r)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hpow : rootOfUnityPow q (innerZMod (x - z) r) *
              rootOfUnityPow q (innerZMod (z - y) s) =
            rootOfUnityPow q (innerZMod x r - innerZMod y s) *
              rootOfUnityPow q (innerZMod z (s - r)) := by
          rw [← rootOfUnityPow_add, ← rootOfUnityPow_add]
          congr 1
          rw [innerZMod_sub_left, innerZMod_sub_left, innerZMod_comm z (s - r),
            innerZMod_sub_left, innerZMod_comm z r, innerZMod_comm z s]
          ring
        rw [mul_assoc (ρ r * ρ s ^ t), hpow]
      rw [h2]
      have hite : ∀ s r : Fin d → ZMod q,
          ∑ z : Fin d → ZMod q, rootOfUnityPow q (innerZMod z (s - r)) =
            if s - r = 0 then (q : ℂ) ^ d else 0 := by
        intro s r
        simp_rw [innerZMod_comm _ (s - r)]
        exact sum_rootOfUnity_inner_eq_ite (s - r)
      simp_rw [hite]
      have hdiag : ∑ r : Fin d → ZMod q, ∑ s : Fin d → ZMod q,
          ρ r * ρ s ^ t * rootOfUnityPow q (innerZMod x r - innerZMod y s) *
            (if s - r = 0 then (q : ℂ) ^ d else 0) =
          ∑ r : Fin d → ZMod q,
            ρ r ^ (t + 1) * rootOfUnityPow q (innerZMod (x - y) r) * (q : ℂ) ^ d := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · simp [pow_succ', innerZMod_sub_left]
        · intro s _ hs
          have hne : s - r ≠ 0 := sub_ne_zero.mpr hs
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hdiag, ← Finset.sum_mul]
      field_simp [hq]

private lemma truncated_coord_sum_eq_zero {q d c : ℕ} [NeZero q]
    (w : Finset (Fin d) → ℝ) (pS : (S : Finset (Fin d)) → (↥S → ZMod q) → ℝ)
    (S : Finset (Fin d)) (r : Fin d → ZMod q) {k₀ : Fin d} (hk₀S : k₀ ∉ S) (hrk₀ : r k₀ ≠ 0) :
    ∑ v : Fin d → ZMod q,
      ((w S * pS S (fun i ↦ v i.1) * ((q : ℝ)⁻¹) ^ (d - c) : ℝ) : ℂ) *
        rootOfUnityPow q (innerZMod v r) = 0 := by
  have hsum_split : ∑ v : Fin d → ZMod q,
      ((w S * pS S (fun i ↦ v i.1) * ((q : ℝ)⁻¹) ^ (d - c) : ℝ) : ℂ) *
        rootOfUnityPow q (innerZMod v r) =
      ∑ z : ZMod q, ∑ v ∈ Finset.univ.filter (fun v : Fin d → ZMod q ↦ v k₀ = z),
        ((w S * pS S (fun i ↦ v i.1) * ((q : ℝ)⁻¹) ^ (d - c) : ℝ) : ℂ) *
          rootOfUnityPow q (innerZMod v r) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext v
      simp
    · intro z₁ _ z₂ _ hz
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      exact hz ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  rw [hsum_split]
  set F₀ := ∑ v ∈ Finset.univ.filter (fun v : Fin d → ZMod q ↦ v k₀ = 0),
      ((w S * pS S (fun i ↦ v i.1) * ((q : ℝ)⁻¹) ^ (d - c) : ℝ) : ℂ) *
        rootOfUnityPow q (innerZMod v r)
  have hz_term : ∀ z : ZMod q,
      ∑ v ∈ Finset.univ.filter (fun v : Fin d → ZMod q ↦ v k₀ = z),
        ((w S * pS S (fun i ↦ v i.1) * ((q : ℝ)⁻¹) ^ (d - c) : ℝ) : ℂ) *
          rootOfUnityPow q (innerZMod v r) =
        rootOfUnityPow q (r k₀ * z) * F₀ := by
    intro z
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun v _ ↦ Function.update v k₀ 0)
      (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
      (fun u hu ↦ ⟨Function.update u k₀ z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by
          ext k
          by_cases hk : k = k₀
          · subst hk
            simpa [Function.update_self] using (Finset.mem_filter.mp hu).2.symm
          · simp [Function.update_of_ne hk]⟩)
      (fun v hv ↦ ?_)
    · ext k
      by_cases hk : k = k₀
      · subst hk
        exact (Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm
      · have := congrFun heq k
        simpa [Function.update_of_ne hk] using this
    · have hvz : v k₀ = z := (Finset.mem_filter.mp hv).2
      have hS_eq : (fun i : S ↦ Function.update v k₀ 0 i.1) = (fun i : S ↦ v i.1) := by
        ext i
        have hi : i.1 ≠ k₀ := fun h ↦ hk₀S (h ▸ i.2)
        simp [Function.update_of_ne hi]
      have hinner_eq : innerZMod v r = r k₀ * z + innerZMod (Function.update v k₀ 0) r := by
        simp only [innerZMod_def]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        simp only [Function.update_self, zero_mul, zero_add, hvz, mul_comm (r k₀) z]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
        simp [Function.update_of_ne hne]
      rw [hS_eq, hinner_eq, rootOfUnityPow_add]
      ring
  simp_rw [hz_term, ← Finset.sum_mul, sum_rootOfUnityPow_mul_eq_ite]
  simp [hrk₀]

/-- **Spectral-truncation Remark (`GaussianCircle21SPARevision.tex:247-255`)**: if `p` selects a
`c`-subset `S` with weight `w S`, draws `v|_S` from a marginal `pS S`, and draws `v|_{Sᶜ}` i.i.d.
uniformly (`q⁻¹` per coordinate), then $\hat{p}(r) = 0$ whenever $r$ has strictly more than $c$
nonzero coordinates. -/
theorem truncated_coord_charFunc_eq_zero {q d c : ℕ} [NeZero q]
    (w : Finset (Fin d) → ℝ)
    (pS : (S : Finset (Fin d)) → (↥S → ZMod q) → ℝ)
    (p : (Fin d → ZMod q) → ℝ)
    (hp_def : ∀ v : Fin d → ZMod q,
      p v = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = c),
        w S * pS S (fun i ↦ v i.1) * ((q : ℝ)⁻¹) ^ (d - c))
    (r : Fin d → ZMod q)
    (hr : c < (Finset.univ.filter fun k : Fin d ↦ r k ≠ 0).card) :
    charFuncZMod p r = 0 := by
  rw [charFuncZMod_def]
  simp_rw [hp_def, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hScard : S.card = c := (Finset.mem_filter.mp hS).2
  have hex : ∃ k : Fin d, k ∉ S ∧ r k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.filter fun k : Fin d ↦ r k ≠ 0) ⊆ S := by
      intro k hk
      by_contra hkS
      exact (Finset.mem_filter.mp hk).2 (hall k hkS)
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨k₀, hk₀S, hrk₀⟩ := hex
  exact truncated_coord_sum_eq_zero w pS S r hk₀S hrk₀

/-- Exact eigenvalue formula in the **spectral-truncation Remark
(`GaussianCircle21SPARevision.tex:250-255`)**: only subsets $S$ of size $c$ containing the
support of $r$ contribute to $\hat{p}(r)$. -/
theorem truncated_coord_charFunc_eq {q d c : ℕ} [NeZero q]
    (w : Finset (Fin d) → ℝ)
    (pS : (S : Finset (Fin d)) → (↥S → ZMod q) → ℝ)
    (p : (Fin d → ZMod q) → ℝ)
    (hp_def : ∀ v : Fin d → ZMod q,
      p v = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = c),
        w S * pS S (fun i ↦ v i.1) * ((q : ℝ)⁻¹) ^ (d - c))
    (r : Fin d → ZMod q) :
    charFuncZMod p r =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = c ∧ ∀ k, r k ≠ 0 → k ∈ S),
        (w S : ℂ) * ∑ vS : ↥S → ZMod q,
          (pS S vS : ℂ) * rootOfUnityPow q (∑ i : ↥S, vS i * r i.1) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [charFuncZMod_def]
  simp_rw [hp_def, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset (Fin d) ↦ ∀ k, r k ≠ 0 → k ∈ S)]
  have hzero : ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = c)).filter
      (fun S ↦ ¬ ∀ k, r k ≠ 0 → k ∈ S),
      ∑ v : Fin d → ZMod q, ((w S * pS S (fun i ↦ v i.1) * ((q : ℝ)⁻¹) ^ (d - c) : ℝ) : ℂ) *
        rootOfUnityPow q (innerZMod v r) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hnot : ¬ ∀ k, r k ≠ 0 → k ∈ S := (Finset.mem_filter.mp hS).2
    push Not at hnot
    obtain ⟨k₀, hrk₀, hk₀S⟩ := hnot
    exact truncated_coord_sum_eq_zero w pS S r hk₀S hrk₀
  rw [hzero, add_zero]
  have hfilt : (Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = c)).filter
      (fun S ↦ ∀ k, r k ≠ 0 → k ∈ S) =
      Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = c ∧ ∀ k, r k ≠ 0 → k ∈ S) := by
    ext S
    simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hScard : S.card = c := (Finset.mem_filter.mp hS).2.1
  have hsupp : ∀ k, r k ≠ 0 → k ∈ S := (Finset.mem_filter.mp hS).2.2
  have hinner : ∀ v : Fin d → ZMod q, innerZMod v r = ∑ i : ↥S, v i.1 * r i.1 := by
    intro v
    rw [innerZMod_def, Finset.sum_coe_sort S (fun k ↦ v k * r k)]
    refine (Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ ?_).symm
    have hrk : r k = 0 := by
      by_contra hne
      exact hkS (hsupp k hne)
    simp [hrk]
  simp_rw [hinner]
  let e : (Fin d → ZMod q) ≃ (↥S → ZMod q) × (↥Sᶜ → ZMod q) :=
    ⟨fun v ↦ (fun i ↦ v i.1, fun i ↦ v i.1),
     fun p k ↦ if hk : k ∈ S then p.1 ⟨k, hk⟩ else p.2 ⟨k, Finset.mem_compl.mpr hk⟩,
     fun v ↦ funext fun k ↦ by by_cases hk : k ∈ S <;> simp [hk],
     fun ⟨u, w'⟩ ↦ Prod.ext (funext fun ⟨k, hk⟩ ↦ by simp [hk])
       (funext fun ⟨k, hk⟩ ↦ by simp [Finset.mem_compl.mp hk])⟩
  rw [← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ u : ↥S → ZMod q, ∀ w' : ↥Sᶜ → ZMod q,
      ((w S * pS S (fun i : ↥S ↦ if h : i.1 ∈ S then u ⟨i.1, h⟩
        else w' ⟨i.1, Finset.mem_compl.mpr h⟩) * ((q : ℝ)⁻¹) ^ (d - c) : ℝ) : ℂ) *
        rootOfUnityPow q (∑ i : ↥S,
          (if h : i.1 ∈ S then u ⟨i.1, h⟩ else w' ⟨i.1, Finset.mem_compl.mpr h⟩) * r i.1) =
      ((w S : ℂ) * ((pS S u : ℂ) * rootOfUnityPow q (∑ i : ↥S, u i * r i.1))) *
        (((q : ℂ)⁻¹) ^ (d - c)) := by
    intro u w'
    have hu : ∀ i : ↥S, (if h : i.1 ∈ S then u ⟨i.1, h⟩
        else w' ⟨i.1, Finset.mem_compl.mpr h⟩) = u i := by
      intro i
      by_cases h : i.1 ∈ S
      · simp [h]
      · exact absurd i.2 h
    simp_rw [hu]
    push_cast
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  have hcard_c : Fintype.card (↥Sᶜ → ZMod q) = q ^ (d - c) := by
    simp [ZMod.card, Fintype.card_coe, hScard]
  have hsum_w : ∀ u : ↥S → ZMod q,
      (∑ _w' : ↥Sᶜ → ZMod q, (w S : ℂ)) *
        ((pS S u : ℂ) * rootOfUnityPow q (∑ i : ↥S, u i * r i.1)) =
      ((q : ℂ) ^ (d - c) * (w S : ℂ)) *
        ((pS S u : ℂ) * rootOfUnityPow q (∑ i : ↥S, u i * r i.1)) := by
    intro u
    rw [Finset.sum_const, Finset.card_univ, hcard_c, nsmul_eq_mul, Nat.cast_pow]
  rw [Finset.sum_congr rfl fun u _ ↦ hsum_w u, ← Finset.mul_sum]
  have hpow0 : (q : ℂ) ^ (d - c) ≠ 0 := pow_ne_zero _ hq0
  calc (((q : ℂ) ^ (d - c) * (w S : ℂ)) *
        ∑ u : ↥S → ZMod q, (pS S u : ℂ) * rootOfUnityPow q (∑ i : ↥S, u i * r i.1)) *
        (((q : ℂ)⁻¹) ^ (d - c))
      = ((w S : ℂ) *
          ∑ u : ↥S → ZMod q, (pS S u : ℂ) * rootOfUnityPow q (∑ i : ↥S, u i * r i.1)) *
          ((q : ℂ) ^ (d - c) * ((q : ℂ)⁻¹) ^ (d - c)) := by ring
    _ = (w S : ℂ) * ∑ u : ↥S → ZMod q, (pS S u : ℂ) * rootOfUnityPow q (∑ i : ↥S, u i * r i.1) := by
        rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_one]

/-- **Spectral-truncation Example ($c = 1$, `GaussianCircle21SPARevision.tex:256-262`)**: if
$\rho_r = 0$ whenever $r$ has $> 1$ nonzero entry and $\rho_0 = 1$, then $P_{xy}$ decomposes
over single coordinates. -/
theorem circulantKernel_trunc_one {q d : ℕ} [NeZero q] (ρ : (Fin d → ZMod q) → ℂ)
    (h0 : ρ 0 = 1)
    (h1 : ∀ r : Fin d → ZMod q, 1 < (Finset.univ.filter fun k ↦ r k ≠ 0).card → ρ r = 0)
    (x y : Fin d → ZMod q) :
    circulantKernel ρ x y = (1 / (q : ℂ) ^ d) *
      (1 + ∑ k : Fin d, ∑ z ∈ Finset.univ.filter (· ≠ (0 : ZMod q)),
        ρ (Pi.single k z) * rootOfUnityPow q ((x k - y k) * z)) := by
  classical
  rw [circulantKernel_def]
  congr 1
  have hsplit : ∑ r : Fin d → ZMod q, ρ r * rootOfUnityPow q (innerZMod (x - y) r) =
      ρ 0 * rootOfUnityPow q (innerZMod (x - y) 0) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦
          (Finset.univ.filter fun k ↦ r k ≠ 0).card = 1),
          ρ r * rootOfUnityPow q (innerZMod (x - y) r) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun r : Fin d → ZMod q ↦
        (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 1)]
    have hgt : ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦
        ¬ (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 1),
        ρ r * rootOfUnityPow q (innerZMod (x - y) r) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hcard : 1 < (Finset.univ.filter fun k ↦ r k ≠ 0).card := by
        have := (Finset.mem_filter.mp hr).2
        omega
      simp [h1 r hcard]
    rw [hgt, add_zero]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun r : Fin d → ZMod q ↦ r = 0)]
    have h0term : ∑ r ∈ (Finset.univ.filter (fun r : Fin d → ZMod q ↦
        (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 1)).filter (· = 0),
        ρ r * rootOfUnityPow q (innerZMod (x - y) r) =
        ρ 0 * rootOfUnityPow q (innerZMod (x - y) 0) := by
      have : (Finset.univ.filter (fun r : Fin d → ZMod q ↦
          (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 1)).filter (· = 0) = {0} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [h], h⟩⟩
      rw [this, Finset.sum_singleton]
    have h1term : (Finset.univ.filter (fun r : Fin d → ZMod q ↦
        (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 1)).filter (· ≠ 0) =
        Finset.univ.filter (fun r : Fin d → ZMod q ↦
          (Finset.univ.filter fun k ↦ r k ≠ 0).card = 1) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hle, hne⟩
        have hpos : 0 < (Finset.univ.filter fun k ↦ r k ≠ 0).card := by
          rw [Finset.card_pos]
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
          exact hne (funext fun k ↦ by simpa using hempty (Finset.mem_univ k))
        omega
      · intro heq
        refine ⟨by omega, ?_⟩
        intro h0r; subst h0r; simp at heq
    rw [h0term, h1term]
  rw [hsplit, h0, innerZMod_zero_right, rootOfUnityPow_zero, mul_one]
  congr 1
  have hsig : ∑ k : Fin d, ∑ z ∈ Finset.univ.filter (· ≠ (0 : ZMod q)),
      ρ (Pi.single k z) * rootOfUnityPow q ((x k - y k) * z) =
      ∑ p ∈ (Finset.univ : Finset (Fin d)).sigma
        (fun _ : Fin d ↦ Finset.univ.filter (· ≠ (0 : ZMod q))),
        ρ (Pi.single p.1 p.2) * rootOfUnityPow q ((x p.1 - y p.1) * p.2) :=
    (Finset.sum_sigma (Finset.univ : Finset (Fin d))
      (fun _ : Fin d ↦ Finset.univ.filter (· ≠ (0 : ZMod q)))
      (fun p : Σ _ : Fin d, ZMod q ↦
        ρ (Pi.single p.1 p.2) * rootOfUnityPow q ((x p.1 - y p.1) * p.2))).symm
  rw [hsig, eq_comm]
  refine Finset.sum_bij
    (fun (p : Σ _ : Fin d, ZMod q) _ ↦ Pi.single p.1 p.2)
    (fun ⟨k, z⟩ hz ↦ ?_)
    (fun ⟨k₁, z₁⟩ hz₁ ⟨k₂, z₂⟩ _ heq ↦ ?_)
    (fun r hr ↦ ?_)
    (fun ⟨k, z⟩ _ ↦ by simp [innerZMod_def, Pi.single_apply])
  · have hz0 : z ≠ 0 := by simpa using (Finset.mem_sigma.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hf : (Finset.univ.filter fun j : Fin d ↦ (Pi.single k z : Fin d → ZMod q) j ≠ 0) =
        {k} := by
      ext j; simp [Pi.single_apply, eq_comm, hz0]
    rw [hf, Finset.card_singleton]
  · have hz₁0 : z₁ ≠ 0 := by simpa using (Finset.mem_sigma.mp hz₁).2
    have hkk : k₁ = k₂ := by
      by_contra hne
      have := congrFun heq k₁
      simp only [Pi.single_apply, hne, ↓reduceIte] at this
      exact hz₁0 this
    subst hkk
    have := congrFun heq k₁
    simp only [Pi.single_apply, ↓reduceIte] at this
    exact Sigma.ext rfl (heq_of_eq this)
  · have hcard : (Finset.univ.filter fun k : Fin d ↦ r k ≠ 0).card = 1 :=
      (Finset.mem_filter.mp hr).2
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
    have hmem : r k ≠ 0 := by
      have : k ∈ Finset.univ.filter (fun j ↦ r j ≠ 0) := by
        rw [hk]; exact Finset.mem_singleton_self k
      exact (Finset.mem_filter.mp this).2
    refine ⟨⟨k, r k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, by simpa using hmem⟩, ?_⟩
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · have hjnot : j ∉ Finset.univ.filter (fun i ↦ r i ≠ 0) := by rw [hk]; simp [hj]
      have hrj : r j = 0 := by simpa using (Finset.mem_filter.not.mp hjnot)
      simp [hj, hrj]

/-- **Spectral-truncation Example ($c = 2$, `GaussianCircle21SPARevision.tex:263-269`)**: if
$\rho_r = 0$ whenever $r$ has $> 2$ nonzero entries and $\rho_0 = 1$, then $P_{xy}$ decomposes
over coordinates and unordered coordinate pairs $\{j < k\}$. -/
theorem circulantKernel_trunc_two {q d : ℕ} [NeZero q] (ρ : (Fin d → ZMod q) → ℂ)
    (h0 : ρ 0 = 1)
    (h2 : ∀ r : Fin d → ZMod q, 2 < (Finset.univ.filter fun k ↦ r k ≠ 0).card → ρ r = 0)
    (x y : Fin d → ZMod q) :
    circulantKernel ρ x y = (1 / (q : ℂ) ^ d) *
      (1 + (∑ k : Fin d, ∑ z ∈ Finset.univ.filter (· ≠ (0 : ZMod q)),
          ρ (Pi.single k z) * rootOfUnityPow q ((x k - y k) * z)) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2),
          ∑ a ∈ Finset.univ.filter (· ≠ (0 : ZMod q)),
            ∑ b ∈ Finset.univ.filter (· ≠ (0 : ZMod q)),
              ρ (Pi.single p.1 a + Pi.single p.2 b) *
                rootOfUnityPow q ((x p.1 - y p.1) * a + (x p.2 - y p.2) * b)) := by
  classical
  rw [circulantKernel_def]
  congr 1
  have hle2 : ∑ r : Fin d → ZMod q, ρ r * rootOfUnityPow q (innerZMod (x - y) r) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦
          (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 2),
        ρ r * rootOfUnityPow q (innerZMod (x - y) r) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun r : Fin d → ZMod q ↦
        (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 2)]
    have hgt : ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦
        ¬ (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 2),
        ρ r * rootOfUnityPow q (innerZMod (x - y) r) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hcard : 2 < (Finset.univ.filter fun k ↦ r k ≠ 0).card := by
        have := (Finset.mem_filter.mp hr).2; omega
      simp [h2 r hcard]
    rw [hgt, add_zero]
  rw [hle2]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun r : Fin d → ZMod q ↦
      (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 1)]
  have hle1_set : (Finset.univ.filter (fun r : Fin d → ZMod q ↦
      (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 2)).filter
      (fun r ↦ (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 1) =
      Finset.univ.filter (fun r : Fin d → ZMod q ↦
        (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 1) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have heq2_set : (Finset.univ.filter (fun r : Fin d → ZMod q ↦
      (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 2)).filter
      (fun r ↦ ¬ (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 1) =
      Finset.univ.filter (fun r : Fin d → ZMod q ↦
        (Finset.univ.filter fun k ↦ r k ≠ 0).card = 2) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hle1_set, heq2_set]
  have hle1_val : ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦
      (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 1),
      ρ r * rootOfUnityPow q (innerZMod (x - y) r) =
      1 + ∑ k : Fin d, ∑ z ∈ Finset.univ.filter (· ≠ (0 : ZMod q)),
        ρ (Pi.single k z) * rootOfUnityPow q ((x k - y k) * z) := by
    let ρ₁ : (Fin d → ZMod q) → ℂ :=
      fun r ↦ if (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 1 then ρ r else 0
    have hzero : circulantKernel ρ₁ x y =
        (1 / (q : ℂ) ^ d) * (1 + ∑ k : Fin d, ∑ z ∈ Finset.univ.filter (· ≠ (0 : ZMod q)),
          ρ (Pi.single k z) * rootOfUnityPow q ((x k - y k) * z)) := by
      have hspec := circulantKernel_trunc_one ρ₁
        (by simp [ρ₁, h0])
        (fun r hr ↦ by simp [ρ₁, Nat.not_le.mpr hr]) x y
      rw [hspec]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
      have hz0 : z ≠ 0 := by simpa using hz
      have hcard1 : (Finset.univ.filter fun j : Fin d ↦ (Pi.single k z : Fin d → ZMod q) j ≠ 0).card
          ≤ 1 := by
        have hf : (Finset.univ.filter fun j : Fin d ↦
            (Pi.single k z : Fin d → ZMod q) j ≠ 0) = {k} := by
          ext j; simp [Pi.single_apply, eq_comm, hz0]
        rw [hf, Finset.card_singleton]
      simp only [ρ₁, hcard1, ↓reduceIte]
    rw [circulantKernel_def] at hzero
    have hqpow : (1 / (q : ℂ) ^ d) ≠ 0 :=
      one_div_ne_zero (pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    have hs := mul_left_cancel₀ hqpow hzero
    rw [← hs]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d → ZMod q))
      (fun r : Fin d → ZMod q ↦ (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 1)]
    have hrest : ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦
        ¬ (Finset.univ.filter fun k ↦ r k ≠ 0).card ≤ 1),
        ρ₁ r * rootOfUnityPow q (innerZMod (x - y) r) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      simp [ρ₁, (Finset.mem_filter.mp hr).2]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp [ρ₁, (Finset.mem_filter.mp hr).2]
  rw [hle1_val]
  congr 1
  have hsig2 : ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2),
      ∑ a ∈ Finset.univ.filter (· ≠ (0 : ZMod q)),
        ∑ b ∈ Finset.univ.filter (· ≠ (0 : ZMod q)),
          ρ (Pi.single p.1 a + Pi.single p.2 b) *
            rootOfUnityPow q ((x p.1 - y p.1) * a + (x p.2 - y p.2) * b) =
      ∑ q' ∈ (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2)).sigma
        (fun _ : Fin d × Fin d ↦
          (Finset.univ.filter (· ≠ (0 : ZMod q))).sigma
            (fun _ : ZMod q ↦ Finset.univ.filter (· ≠ (0 : ZMod q)))),
        ρ (Pi.single q'.1.1 q'.2.1 + Pi.single q'.1.2 q'.2.2) *
          rootOfUnityPow q ((x q'.1.1 - y q'.1.1) * q'.2.1 +
            (x q'.1.2 - y q'.1.2) * q'.2.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_sigma]
  rw [hsig2, eq_comm]
  refine Finset.sum_bij
    (fun (q' : Σ _ : Fin d × Fin d, Σ _ : ZMod q, ZMod q) _ ↦
      Pi.single q'.1.1 q'.2.1 + Pi.single q'.1.2 q'.2.2)
    (fun ⟨⟨j, k⟩, a, b⟩ h ↦ ?_)
    (fun ⟨⟨j₁, k₁⟩, a₁, b₁⟩ h₁ ⟨⟨j₂, k₂⟩, a₂, b₂⟩ h₂ heq ↦ ?_)
    (fun r hr ↦ ?_)
    (fun ⟨⟨j, k⟩, a, b⟩ _ ↦ ?_)
  · have hjk : j < k := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).1).2
    have ha0 : a ≠ 0 := by simpa using (Finset.mem_sigma.mp (Finset.mem_sigma.mp h).2).1
    have hb0 : b ≠ 0 := by simpa using (Finset.mem_sigma.mp (Finset.mem_sigma.mp h).2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hf : (Finset.univ.filter fun i : Fin d ↦
        (Pi.single j a + Pi.single k b : Fin d → ZMod q) i ≠ 0) = {j, k} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hij : i = j <;> by_cases hik : i = k <;>
        simp [hij, hik, hjk.ne, hjk.ne.symm, ha0, hb0]
    rw [hf, Finset.card_pair hjk.ne]
  · have hjk₁ : j₁ < k₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).1).2
    have hjk₂ : j₂ < k₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).1).2
    have ha₁ : a₁ ≠ 0 := by simpa using (Finset.mem_sigma.mp (Finset.mem_sigma.mp h₁).2).1
    have hb₁ : b₁ ≠ 0 := by simpa using (Finset.mem_sigma.mp (Finset.mem_sigma.mp h₁).2).2
    have ha₂ : a₂ ≠ 0 := by simpa using (Finset.mem_sigma.mp (Finset.mem_sigma.mp h₂).2).1
    have hb₂ : b₂ ≠ 0 := by simpa using (Finset.mem_sigma.mp (Finset.mem_sigma.mp h₂).2).2
    have hsupp : ({j₁, k₁} : Finset (Fin d)) = {j₂, k₂} := by
      ext i
      have h1i : (Pi.single j₁ a₁ + Pi.single k₁ b₁ : Fin d → ZMod q) i ≠ 0 ↔
          i ∈ ({j₁, k₁} : Finset _) := by
        by_cases hij : i = j₁ <;> by_cases hik : i = k₁ <;>
          simp [hij, hik, hjk₁.ne, hjk₁.ne.symm, ha₁, hb₁]
      have h2i : (Pi.single j₂ a₂ + Pi.single k₂ b₂ : Fin d → ZMod q) i ≠ 0 ↔
          i ∈ ({j₂, k₂} : Finset _) := by
        by_cases hij : i = j₂ <;> by_cases hik : i = k₂ <;>
          simp [hij, hik, hjk₂.ne, hjk₂.ne.symm, ha₂, hb₂]
      rw [← h1i, ← h2i, heq]
    have hj : j₁ = j₂ := by
      have hj1_mem : j₁ ∈ ({j₂, k₂} : Finset (Fin d)) := hsupp ▸ Finset.mem_insert_self j₁ _
      have hj2_mem : j₂ ∈ ({j₁, k₁} : Finset (Fin d)) :=
        hsupp.symm ▸ Finset.mem_insert_self j₂ _
      rcases Finset.mem_insert.mp hj1_mem with h1 | h1
      · exact h1
      · rcases Finset.mem_insert.mp hj2_mem with h2 | h2
        · exact h2.symm
        · simp only [Finset.mem_singleton] at h1 h2; omega
    have hk : k₁ = k₂ := by
      have hk1_mem : k₁ ∈ ({j₂, k₂} : Finset (Fin d)) :=
        hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hk1_mem with h1 | h1
      · omega
      · exact Finset.mem_singleton.mp h1
    subst hj hk
    have ha : a₁ = a₂ := by
      have := congrFun heq j₁; simpa [Pi.single_apply, hjk₁.ne] using this
    have hb : b₁ = b₂ := by
      have := congrFun heq k₁; simpa [Pi.single_apply, hjk₁.ne.symm] using this
    subst ha hb; rfl
  · have hcard : (Finset.univ.filter fun k : Fin d ↦ r k ≠ 0).card = 2 :=
      (Finset.mem_filter.mp hr).2
    obtain ⟨j, k, hjk, hpair⟩ := Finset.card_eq_two.mp hcard
    have hjr : r j ≠ 0 := by
      have : j ∈ Finset.univ.filter (fun i ↦ r i ≠ 0) := by rw [hpair]; simp
      exact (Finset.mem_filter.mp this).2
    have hkr : r k ≠ 0 := by
      have : k ∈ Finset.univ.filter (fun i ↦ r i ≠ 0) := by rw [hpair]; simp
      exact (Finset.mem_filter.mp this).2
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · refine ⟨⟨(j, k), ⟨r j, r k⟩⟩, ?_, ?_⟩
      · exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_sigma.mpr ⟨by simpa using hjr, by simpa using hkr⟩⟩
      · ext i
        by_cases hij : i = j <;> by_cases hik : i = k
        · omega
        · simp [hij, hlt.ne]
        · simp [hik, hlt.ne.symm]
        · have hnot : i ∉ Finset.univ.filter (fun t ↦ r t ≠ 0) := by rw [hpair]; simp [hij, hik]
          have hri : r i = 0 := by simpa using (Finset.mem_filter.not.mp hnot)
          simp [hij, hik, hri]
    · refine ⟨⟨(k, j), ⟨r k, r j⟩⟩, ?_, ?_⟩
      · exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_sigma.mpr ⟨by simpa using hkr, by simpa using hjr⟩⟩
      · ext i
        by_cases hij : i = j <;> by_cases hik : i = k
        · omega
        · simp [hij, hlt.ne]
        · simp [hik, hlt.ne.symm]
        · have hnot : i ∉ Finset.univ.filter (fun t ↦ r t ≠ 0) := by rw [hpair]; simp [hij, hik]
          have hri : r i = 0 := by simpa using (Finset.mem_filter.not.mp hnot)
          simp [hij, hik, hri]
  · simp only [innerZMod_def, Pi.add_apply, Pi.single_apply, mul_add]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']

end

end Papers.arxiv_2602_19469
