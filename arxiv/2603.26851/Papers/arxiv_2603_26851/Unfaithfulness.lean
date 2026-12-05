module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangzhou Liu, "The nontrivial kernel of
   Manturov-Nikonov map from classical braids to virtual braids", arXiv:2603.26851,
   https://arxiv.org/abs/2603.26851v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Braid.BraidCenter
public import PaperLib.KnotTheory.Burau.BigelowKernel
public import Papers.arxiv_2603_26851.StrandProjection
public import Papers.arxiv_2603_26851.CoveringMap
public import Papers.arxiv_2603_26851.LinearRepresentation

import PaperLib.KnotTheory.Burau.HeckeTower

/-!
# Unfaithfulness of the Manturov–Nikonov Map from Classical Braids to Virtual Braids

This module assembles the composite Manturov–Nikonov group homomorphism
$\rho \circ f_d \circ p_k : PB_{n+1} \to \mathrm{GL}_n(\mathbb{Z}[t^{\pm 1}, s^{\pm 1}])$ and proves
all main results of Yangzhou Liu, *"The nontrivial kernel of Manturov-Nikonov map from classical
braids to virtual braids"* (`arXiv:2603.26851v1`):

1. **Composite Manturov–Nikonov Homomorphisms** (`manturovNikonovHom`,
   `manturovNikonovUniversalHom`) over arbitrary commutative rings with unit parameters $t, s$ and
   universally over `LaurentPolynomial.BivariateLaurent ℤ`.
2. **Pure Burau-Kernel Subgroup Embedding** (`pureReversedLiftHom`,
   `pureBurauKernel_map_le_ker_manturovNikonovHom`,
   `pureBurauKernel_map_le_ker_manturovNikonovUniversalHom`): for $m \le k$, the pure $m$-strand
   Burau kernel embeds injectively as a subgroup into $\ker(\rho \circ f_d \circ p_k)$ (`main.tex`,
   Abstract line 21, Introduction line 30, and Section 3 lines 112–122).
3. **Theorem 1** (`bigelowMNLift`, `not_injective_manturovNikonovUniversalHom_of_five_le`,
   `not_injective_manturovNikonovHom_of_five_le`): $\rho \circ f_d \circ p_k$ is unfaithful whenever
   the 1-indexed tracked strand satisfies $k \ge 6$ (`5 ≤ k.1`) for every $d \in \mathbb{Z}$.
4. **Theorem 2 & Proof-Witness Analysis** (`not_injective_manturovNikonovUniversalHom_even_one`,
   `not_injective_manturovNikonovHom_even_one`, `not_injective_manturovNikonovUniversalHom_one`,
   `injective_manturovNikonovUniversalHom_zero`,
   `det_manturovNikonovUniversalHom_sigma_inv_even_pow`,
   `sigma_inv_even_pow_not_mem_ker_manturovNikonovUniversalHom`,
   `sigma_inv_sq_not_mem_ker_manturovNikonovUniversalHom_two`): unfaithfulness of
   $\rho \circ f_1 \circ p_k$ for all $n = 2m$ ($m \ge 1$) via the inverse central full twist
   $(\Delta_{n+1}^2)^{-1} \in PB_{n+1}$, sharpness at $n = 0$, and determinant refutation of the
   candidate witness $\sigma_k^{-2m}$.

## Main declarations

- `Papers.arxiv_2603_26851.manturovNikonovHom`,
  `Papers.arxiv_2603_26851.manturovNikonovUniversalHom`
- `Papers.arxiv_2603_26851.pureReversedLiftHom`,
  `Papers.arxiv_2603_26851.pureReversedLiftHom_injective`,
  `Papers.arxiv_2603_26851.manturovNikonovHom_pureReversedLiftHom`,
  `Papers.arxiv_2603_26851.burau_prefixIncl_eq_one_of_eq_one`,
  `Papers.arxiv_2603_26851.pureBurauKernel_map_le_ker_manturovNikonovHom`,
  `Papers.arxiv_2603_26851.pureBurauKernel_map_le_ker_manturovNikonovUniversalHom`
- `Papers.arxiv_2603_26851.bigelowMNLift`, `Papers.arxiv_2603_26851.bigelowMNLift_ne_one`,
  `Papers.arxiv_2603_26851.strandProjHom_bigelowMNLift`,
  `Papers.arxiv_2603_26851.strandProjHom_bigelowMNLift_five`,
  `Papers.arxiv_2603_26851.not_injective_manturovNikonovUniversalHom_of_five_le`,
  `Papers.arxiv_2603_26851.not_injective_manturovNikonovHom_of_five_le`
- `Papers.arxiv_2603_26851.not_injective_manturovNikonovUniversalHom_one`,
  `Papers.arxiv_2603_26851.not_injective_manturovNikonovUniversalHom_even_one`,
  `Papers.arxiv_2603_26851.not_injective_manturovNikonovHom_even_one`,
  `Papers.arxiv_2603_26851.injective_manturovNikonovUniversalHom_zero`,
  `Papers.arxiv_2603_26851.det_manturovNikonovUniversalHom_sigma_inv_even_pow`,
  `Papers.arxiv_2603_26851.sigma_inv_even_pow_not_mem_ker_manturovNikonovUniversalHom`,
  `Papers.arxiv_2603_26851.sigma_inv_sq_not_mem_ker_manturovNikonovUniversalHom_two`

## Source correspondence

- `main.tex` (`arXiv:2603.26851v1`):
  - Lines 17–21, 30: `manturovNikonovHom`, `manturovNikonovUniversalHom`, `pureReversedLiftHom`,
    `pureBurauKernel_map_le_ker_manturovNikonovUniversalHom`.
  - Lines 104–123 (Theorem 1): `bigelowMNLift`, `strandProjHom_bigelowMNLift_five`,
    `not_injective_manturovNikonovUniversalHom_of_five_le`,
    `not_injective_manturovNikonovHom_of_five_le`.
  - Lines 125–130 (Theorem 2): `not_injective_manturovNikonovUniversalHom_even_one`,
    `not_injective_manturovNikonovHom_even_one`,
    `sigma_inv_even_pow_not_mem_ker_manturovNikonovUniversalHom`.

## Formalization Notes

See `README.md#formalization-notes` regarding the candidate element $\sigma_k^{-2m}$ in the
proof of Theorem 2 (`main.tex`, lines 128–130) and its replacement by $(\Delta_{n+1}^2)^{-1}$.
-/

public section

namespace Papers.arxiv_2603_26851

open TauCeti TauCeti.KnotTheory KnotTheory PaperLib

/-! ### 1. Composite Manturov–Nikonov Homomorphism $\rho \circ f_d \circ p_k$ -/

section CompositeMap

/-- Composite Manturov–Nikonov pure-braid group homomorphism
$\rho \circ f_d \circ p_k : PB_{n+1} \to \mathrm{GL}_n(R)$ over any commutative ring `R` and units
`t s : Rˣ` (`main.tex`, lines 17–19). -/
def manturovNikonovHom (n : ℕ) (k : Fin (n + 1)) (d : ℤ) {R : Type*} [CommRing R] (t s : Rˣ) :
    BraidGroup.pureSubgroup (n + 1) →* Matrix.GeneralLinearGroup (Fin n) R :=
  (mnLinearRep n t s).comp ((pureVirtualCoveringHom n d).comp (strandProjHom n k))

/-- Definitional decomposition of `manturovNikonovHom` as `mnLinearRep ∘ pureVirtualCoveringHom ∘
strandProjHom`. -/
theorem manturovNikonovHom_def (n : ℕ) (k : Fin (n + 1)) (d : ℤ) {R : Type*} [CommRing R]
    (t s : Rˣ) :
    manturovNikonovHom n k d t s =
      (mnLinearRep n t s).comp ((pureVirtualCoveringHom n d).comp (strandProjHom n k)) := (rfl)

/-- Pointwise evaluation of `manturovNikonovHom n k d t s` on a pure braid `b`. -/
@[simp, grind =] theorem manturovNikonovHom_apply (n : ℕ) (k : Fin (n + 1)) (d : ℤ) {R : Type*}
    [CommRing R] (t s : Rˣ) (b : BraidGroup.pureSubgroup (n + 1)) :
    manturovNikonovHom n k d t s b =
      mnLinearRep n t s (pureVirtualCoveringHom n d (strandProjHom n k b)) := (rfl)

/-- Scalar functoriality of `manturovNikonovHom` along any ring homomorphism `φ : R →+* S`. -/
theorem map_manturovNikonovHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (k : Fin (n + 1)) (d : ℤ) (t s : Rˣ) (b : BraidGroup.pureSubgroup (n + 1)) :
    Matrix.GeneralLinearGroup.map φ (manturovNikonovHom n k d t s b) =
      manturovNikonovHom n k d (Units.map φ.toMonoidHom t) (Units.map φ.toMonoidHom s) b := by
  simp [manturovNikonovHom_apply]

/-- Universal Manturov–Nikonov pure-braid group homomorphism
$\rho \circ f_d \circ p_k : PB_{n+1} \to \mathrm{GL}_n(\mathbb{Z}[t^{\pm 1}, s^{\pm 1}])$ over
`LaurentPolynomial.BivariateLaurent ℤ`, with $t = x$ (`varXUnit ℤ`) and $s = y$ (`varYUnit ℤ`). -/
noncomputable def manturovNikonovUniversalHom (n : ℕ) (k : Fin (n + 1)) (d : ℤ) :
    BraidGroup.pureSubgroup (n + 1) →*
      Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial.BivariateLaurent ℤ) :=
  manturovNikonovHom n k d (LaurentPolynomial.varXUnit ℤ) (LaurentPolynomial.varYUnit ℤ)

/-- Definitional formula for `manturovNikonovUniversalHom`. -/
theorem manturovNikonovUniversalHom_def (n : ℕ) (k : Fin (n + 1)) (d : ℤ) :
    manturovNikonovUniversalHom n k d =
      manturovNikonovHom n k d (LaurentPolynomial.varXUnit ℤ) (LaurentPolynomial.varYUnit ℤ) :=
  (rfl)

/-- Pointwise evaluation of `manturovNikonovUniversalHom n k d` via `mnUniversalLinearRep`. -/
@[simp, grind =] theorem manturovNikonovUniversalHom_apply (n : ℕ) (k : Fin (n + 1)) (d : ℤ)
    (b : BraidGroup.pureSubgroup (n + 1)) :
    manturovNikonovUniversalHom n k d b =
      mnUniversalLinearRep n (pureVirtualCoveringHom n d (strandProjHom n k b)) := by
  rw [manturovNikonovUniversalHom_def, manturovNikonovHom_apply, mnUniversalLinearRep_def]

/-- Specializing `manturovNikonovUniversalHom n k d b` via `LaurentPolynomial.evalTwo` recovers
`manturovNikonovHom n k d t s b` over any commutative ring `R` and units `t s : Rˣ`. -/
theorem evalTwo_manturovNikonovUniversalHom {R : Type*} [CommRing R] (n : ℕ) (k : Fin (n + 1))
    (d : ℤ) (t s : Rˣ) (b : BraidGroup.pureSubgroup (n + 1)) :
    Matrix.GeneralLinearGroup.map (LaurentPolynomial.evalTwo (Int.castRingHom R) t s)
        (manturovNikonovUniversalHom n k d b) =
      manturovNikonovHom n k d t s b := by
  rw [manturovNikonovUniversalHom_apply, evalTwo_mnUniversalLinearRep, manturovNikonovHom_apply]

end CompositeMap

/-! ### 2. Pure Burau-Kernel Subgroup Embedding -/

section BurauKernelEmbedding

/-- Reversed contiguous pure-braid lift homomorphism $PB_m \to PB_{n+1}$ (`m ≤ k.1`), placing
`BraidGroup.strandRev m b` on the `m` strands immediately below `k` so that `strandProjHom n k`
projects it to the classical Artin braid `BraidGroup.prefixIncl m n _ b` (`main.tex`, lines
112–117). -/
def pureReversedLiftHom {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1) :
    BraidGroup.pureSubgroup m →* BraidGroup.pureSubgroup (n + 1) where
  toFun b := ⟨BraidGroup.shiftIncl (k.1 - m) m (n + 1) (by have := k.2; omega)
      (BraidGroup.strandRev m b.1),
    BraidGroup.shiftIncl_mem_pureSubgroup _
      (by rw [BraidGroup.strandRev_mem_pureSubgroup_iff]; exact b.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)

/-- Definitional formula for `pureReversedLiftHom k hm b`. -/
theorem pureReversedLiftHom_def {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1)
    (b : BraidGroup.pureSubgroup m) :
    pureReversedLiftHom k hm b =
      ⟨BraidGroup.shiftIncl (k.1 - m) m (n + 1) (by have := k.2; omega)
          (BraidGroup.strandRev m b.1),
        BraidGroup.shiftIncl_mem_pureSubgroup _
          (by rw [BraidGroup.strandRev_mem_pureSubgroup_iff]; exact b.2)⟩ := (rfl)

/-- Underlying braid of `pureReversedLiftHom k hm b` in `BraidGroup (n + 1)`. -/
@[simp, grind =] theorem coe_pureReversedLiftHom {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1)
    (b : BraidGroup.pureSubgroup m) :
    (pureReversedLiftHom k hm b : BraidGroup (n + 1)) =
      BraidGroup.shiftIncl (k.1 - m) m (n + 1) (by have := k.2; omega)
        (BraidGroup.strandRev m b.1) := (rfl)

/-- For every `m ≤ k.1`, `pureReversedLiftHom k hm` is injective. -/
theorem pureReversedLiftHom_injective {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1) :
    Function.Injective (pureReversedLiftHom k hm) := fun a b hab ↦ by
  apply Subtype.ext
  refine (BraidGroup.strandRev m).injective
    (shiftIncl_injective (d := k.1 - m) (m := m) (n := n + 1) (by have := k.2; omega) ?_)
  simpa only [coe_pureReversedLiftHom] using congrArg Subtype.val hab

/-- Under `strandProjHom n k`, `pureReversedLiftHom k hm b` projects to
`CylindricalBraidGroup.ofBraid n (BraidGroup.prefixIncl m n _ b.1)`. -/
theorem strandProjHom_pureReversedLiftHom {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1)
    (b : BraidGroup.pureSubgroup m) :
    (strandProjHom n k (pureReversedLiftHom k hm b) : CylindricalBraidGroup n) =
      CylindricalBraidGroup.ofBraid n (BraidGroup.prefixIncl m n (by have := k.2; omega) b.1) :=
  coe_strandProjHom_shiftIncl_strandRev k hm b.2

/-- Evaluating `manturovNikonovHom n k d t s` on `pureReversedLiftHom k hm b` recovers the
classical unreduced Burau image `burau n t (BraidGroup.prefixIncl m n _ b.1)` (`main.tex`, lines
119–120: $(\rho \circ f_d \circ p_k)(\tilde{\alpha}) = \rho(f_d(\alpha)) = \rho(\alpha) =
\psi(\alpha)$). -/
theorem manturovNikonovHom_pureReversedLiftHom {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1)
    (d : ℤ) {R : Type*} [CommRing R] (t s : Rˣ) (b : BraidGroup.pureSubgroup m) :
    manturovNikonovHom n k d t s (pureReversedLiftHom k hm b) =
      burau n t (BraidGroup.prefixIncl m n (by have := k.2; omega) b.1) := by
  rw [manturovNikonovHom_apply, pureVirtualCoveringHom_apply, strandProjHom_pureReversedLiftHom,
    virtualCoveringHom_ofBraid, mnLinearRep_ofBraid]

/-- Prefix strand inclusion `BraidGroup.prefixIncl m n h` preserves membership in the kernel of the
unreduced Burau representation `TauCeti.KnotTheory.burau`. -/
theorem burau_prefixIncl_eq_one_of_eq_one {m n : ℕ} (h : m ≤ n) {R : Type*} [CommRing R]
    {t : Rˣ} {b : BraidGroup m} (hb : burau m t b = 1) :
    burau n t (BraidGroup.prefixIncl m n h b) = 1 := by
  rcases m with _ | r
  · rw [BraidGroup.eq_one_of_le_one (Nat.zero_le 1) b, map_one, map_one]
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = r + q + 1 := ⟨n - (r + 1), by omega⟩
    have heq : BraidGroup.prefixIncl (r + 1) (r + q + 1) h = BraidGroup.castAdd (n := r) q :=
      BraidGroup.hom_ext fun i ↦ by
        rw [BraidGroup.prefixIncl_sigma, BraidGroup.castAdd_sigma]
        exact congrArg BraidGroup.sigma (Fin.ext rfl)
    rw [heq]
    exact burau_castAdd_eq_one_of_eq_one hb

/-- **Pure Burau-Kernel Subgroup Embedding (General Ring)**: for every `m ≤ k.1` and `d : ℤ`, the
injective image under `pureReversedLiftHom k hm` of the pure `m`-strand Burau kernel
`(burau m t).ker.comap (BraidGroup.pureSubgroup m).subtype` is a subgroup of
`(manturovNikonovHom n k d t s).ker`. -/
theorem pureBurauKernel_map_le_ker_manturovNikonovHom {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1)
    (d : ℤ) {R : Type*} [CommRing R] (t s : Rˣ) :
    Subgroup.map (pureReversedLiftHom k hm)
        ((burau m t).ker.comap (BraidGroup.pureSubgroup m).subtype) ≤
      (manturovNikonovHom n k d t s).ker := by
  rintro _ ⟨b, hb, rfl⟩
  rw [MonoidHom.mem_ker, manturovNikonovHom_pureReversedLiftHom]
  exact burau_prefixIncl_eq_one_of_eq_one _ (MonoidHom.mem_ker.mp (Subgroup.mem_comap.mp hb))

/-- **Pure Burau-Kernel Subgroup Embedding (Universal Bivariate Ring, `main.tex` Abstract line 21 &
Intro line 30)**: for every `m ≤ k.1` and `d : ℤ`, the injective image under
`pureReversedLiftHom k hm` of the universal pure `m`-strand Burau kernel
`(burau m (LaurentPolynomial.genericUnit ℤ)).ker.comap (BraidGroup.pureSubgroup m).subtype` is a
subgroup of `(manturovNikonovUniversalHom n k d).ker`. -/
theorem pureBurauKernel_map_le_ker_manturovNikonovUniversalHom {m n : ℕ} (k : Fin (n + 1))
    (hm : m ≤ k.1) (d : ℤ) :
    Subgroup.map (pureReversedLiftHom k hm)
        ((burau m (LaurentPolynomial.genericUnit ℤ)).ker.comap
          (BraidGroup.pureSubgroup m).subtype) ≤
      (manturovNikonovUniversalHom n k d).ker := by
  rintro _ ⟨b, hb, rfl⟩
  have hb_uni : burau m (LaurentPolynomial.genericUnit ℤ) b.1 = 1 :=
    MonoidHom.mem_ker.mp (Subgroup.mem_comap.mp hb)
  have hb_biv : burau m (LaurentPolynomial.varXUnit ℤ) b.1 = 1 := by
    have hunit : Units.map
        (LaurentPolynomial.C :
          LaurentPolynomial ℤ →+* LaurentPolynomial.BivariateLaurent ℤ).toMonoidHom
        (LaurentPolynomial.genericUnit ℤ) = LaurentPolynomial.varXUnit ℤ :=
      Units.ext <| by
        simp [LaurentPolynomial.varXUnit_val, LaurentPolynomial.varX_def]
    have hmap := map_burau
      (LaurentPolynomial.C : LaurentPolynomial ℤ →+* LaurentPolynomial.BivariateLaurent ℤ) m
      (LaurentPolynomial.genericUnit ℤ) b.1
    rw [hb_uni, map_one, hunit] at hmap
    exact hmap.symm
  exact pureBurauKernel_map_le_ker_manturovNikonovHom k hm d
    (LaurentPolynomial.varXUnit ℤ) (LaurentPolynomial.varYUnit ℤ) ⟨b, hb_biv, rfl⟩

end BurauKernelEmbedding

/-! ### 3. Theorem 1: Unfaithfulness for $k \ge 6$ (`5 ≤ k.1`) and All $d \in \mathbb{Z}$ -/

section TheoremOne

/-- Explicit pure-braid kernel lift $\tilde{\alpha} \in PB_{n+1}$ (`5 ≤ k.1`) of Bigelow's
five-strand Burau kernel braid `KnotTheory.bigelowBraid` (`main.tex`, lines 109–117). -/
def bigelowMNLift (n : ℕ) (k : Fin (n + 1)) (hk : 5 ≤ k.1) :
    BraidGroup.pureSubgroup (n + 1) :=
  pureReversedLiftHom k hk ⟨bigelowBraid, bigelowBraid_mem_pureSubgroup⟩

/-- Definitional formula for `bigelowMNLift n k hk`. -/
theorem bigelowMNLift_def (n : ℕ) (k : Fin (n + 1)) (hk : 5 ≤ k.1) :
    bigelowMNLift n k hk =
      pureReversedLiftHom k hk ⟨bigelowBraid, bigelowBraid_mem_pureSubgroup⟩ := (rfl)

/-- The lifted pure braid `bigelowMNLift n k hk` is nontrivial in `BraidGroup.pureSubgroup (n + 1)`.
-/
theorem bigelowMNLift_ne_one (n : ℕ) (k : Fin (n + 1)) (hk : 5 ≤ k.1) :
    bigelowMNLift n k hk ≠ 1 := fun h1 ↦
  bigelowBraid_ne_one <| congrArg Subtype.val <|
    pureReversedLiftHom_injective k hk (h1.trans (map_one _).symm)

/-- Under `strandProjHom n k`, `bigelowMNLift n k hk` projects to the bottom-five-strand inclusion
of `KnotTheory.bigelowBraid` inside `CylindricalBraidGroup n`. -/
theorem strandProjHom_bigelowMNLift (n : ℕ) (k : Fin (n + 1)) (hk : 5 ≤ k.1) :
    (strandProjHom n k (bigelowMNLift n k hk) : CylindricalBraidGroup n) =
      CylindricalBraidGroup.ofBraid n
        (BraidGroup.prefixIncl 5 n (by have := k.2; omega) bigelowBraid) :=
  strandProjHom_pureReversedLiftHom k hk ⟨bigelowBraid, bigelowBraid_mem_pureSubgroup⟩

/-- Exact six-strand projection identity $p_6(\tilde{\alpha}) = \alpha$ (`main.tex`, line 117) at
`n = 5` and `k = Fin.last 5` (1-indexed $k = 6$). -/
theorem strandProjHom_bigelowMNLift_five :
    (strandProjHom 5 (Fin.last 5) (bigelowMNLift 5 (Fin.last 5) le_rfl) :
        CylindricalBraidGroup 5) =
      CylindricalBraidGroup.ofBraid 5 bigelowBraid := by
  rw [strandProjHom_bigelowMNLift, BraidGroup.prefixIncl_refl]

/-- `manturovNikonovHom n k d t s` annihilates `bigelowMNLift n k hk` over every commutative ring
`R`, every pair of units `t s : Rˣ`, and every `d : ℤ` (`main.tex`, lines 119–122). -/
@[grind =] theorem manturovNikonovHom_bigelowMNLift (n : ℕ) (k : Fin (n + 1)) (hk : 5 ≤ k.1)
    (d : ℤ) {R : Type*} [CommRing R] (t s : Rˣ) :
    manturovNikonovHom n k d t s (bigelowMNLift n k hk) = 1 := by
  rw [bigelowMNLift_def, manturovNikonovHom_pureReversedLiftHom]
  exact burau_prefixIncl_eq_one_of_eq_one _ (burau_bigelowBraid t)

/-- `manturovNikonovUniversalHom n k d` annihilates `bigelowMNLift n k hk` for every `d : ℤ`. -/
@[grind =] theorem manturovNikonovUniversalHom_bigelowMNLift (n : ℕ) (k : Fin (n + 1))
    (hk : 5 ≤ k.1) (d : ℤ) :
    manturovNikonovUniversalHom n k d (bigelowMNLift n k hk) = 1 :=
  manturovNikonovHom_bigelowMNLift n k hk d _ _

/-- **Theorem 1 (`arXiv:2603.26851v1`, General Commutative Ring Form)**: for every `n : ℕ`, every
0-indexed strand `k : Fin (n + 1)` with `5 ≤ k.1` (1-indexed $k \ge 6$), every covering degree
`d : ℤ`, and every commutative ring `R` with units `t s : Rˣ`, `manturovNikonovHom n k d t s` is not
injective. -/
theorem not_injective_manturovNikonovHom_of_five_le {n : ℕ} (k : Fin (n + 1)) (hk : 5 ≤ k.1)
    (d : ℤ) {R : Type*} [CommRing R] (t s : Rˣ) :
    ¬ Function.Injective (manturovNikonovHom n k d t s) := fun hinj ↦
  bigelowMNLift_ne_one n k hk
    (hinj ((manturovNikonovHom_bigelowMNLift n k hk d t s).trans (map_one _).symm))

/-- **Theorem 1 (`arXiv:2603.26851v1`, `main.tex` lines 104–123)**: for every `n : ℕ`, every
0-indexed strand `k : Fin (n + 1)` with `5 ≤ k.1` (1-indexed $k \ge 6$), and every covering degree
`d : ℤ`, the Manturov–Nikonov homomorphism `manturovNikonovUniversalHom n k d` over
$\mathbb{Z}[t^{\pm 1}, s^{\pm 1}]$ is not injective. -/
theorem not_injective_manturovNikonovUniversalHom_of_five_le {n : ℕ} (k : Fin (n + 1))
    (hk : 5 ≤ k.1) (d : ℤ) :
    ¬ Function.Injective (manturovNikonovUniversalHom n k d) :=
  not_injective_manturovNikonovHom_of_five_le k hk d _ _

end TheoremOne

/-! ### 4. Theorem 2: Unfaithfulness at $d = 1$ and Proof-Witness Refutation -/

section TheoremTwoAndErrata

/-- For `1 ≤ n` (so `2 ≤ n + 1`), the inverse central pure full twist
`(BraidGroup.pureFullTwist (n + 1))⁻¹` is nontrivial in `BraidGroup.pureSubgroup (n + 1)`. -/
theorem pureFullTwist_inv_ne_one {n : ℕ} (hn : 1 ≤ n) :
    (BraidGroup.pureFullTwist (n + 1))⁻¹ ≠ 1 := fun h1 ↦ by
  have hord := BraidGroup.orderOf_pureFullTwist (n := n + 1) (by omega)
  rw [inv_eq_one.mp h1, orderOf_one] at hord
  exact Nat.one_ne_zero hord

/-- Under `strandProjHom n k`, `(BraidGroup.pureFullTwist (n + 1))⁻¹` projects to `zeta ^ n` for
every strand index `k : Fin (n + 1)`. -/
theorem strandProjHom_pureFullTwist_inv (n : ℕ) (k : Fin (n + 1)) :
    (strandProjHom n k (BraidGroup.pureFullTwist (n + 1))⁻¹ : CylindricalBraidGroup n) =
      (CylindricalBraidGroup.zeta : CylindricalBraidGroup n) ^ n := by
  have heq : (BraidGroup.pureFullTwist (n + 1))⁻¹ =
      ⟨(BraidGroup.fullTwist (n + 1))⁻¹,
        Subgroup.inv_mem _ (BraidGroup.fullTwist_mem_pureSubgroup (n + 1))⟩ :=
    Subtype.ext (by simp)
  rw [heq, strandProjHom_fullTwist_inv]

/-- At covering degree `d = 1`, `manturovNikonovHom n k 1 t s` annihilates
`(BraidGroup.pureFullTwist (n + 1))⁻¹` via $p_k((\Delta_{n+1}^2)^{-1}) = \zeta^n$,
$f_1(\zeta^n) = \zeta^n$, and $\rho(\zeta)^n = I_n$. -/
@[grind =] theorem manturovNikonovHom_pureFullTwist_inv_one (n : ℕ) (k : Fin (n + 1)) {R : Type*}
    [CommRing R] (t s : Rˣ) :
    manturovNikonovHom n k 1 t s (BraidGroup.pureFullTwist (n + 1))⁻¹ = 1 := by
  rw [manturovNikonovHom_apply, pureVirtualCoveringHom_apply, strandProjHom_pureFullTwist_inv,
    virtualCoveringHom_one_eq_ofCylindrical, map_pow,
    VirtualCylindricalBraidGroup.ofCylindrical_zeta, map_pow, mnLinearRep_zeta,
    cyclicShiftGL_pow_self]

/-- At covering degree `d = 1`, `manturovNikonovUniversalHom n k 1` annihilates
`(BraidGroup.pureFullTwist (n + 1))⁻¹`. -/
@[grind =] theorem manturovNikonovUniversalHom_pureFullTwist_inv_one (n : ℕ) (k : Fin (n + 1)) :
    manturovNikonovUniversalHom n k 1 (BraidGroup.pureFullTwist (n + 1))⁻¹ = 1 :=
  manturovNikonovHom_pureFullTwist_inv_one n k _ _

/-- For every `1 ≤ n`, every strand `k : Fin (n + 1)`, and every commutative ring `R` with units
`t s : Rˣ`, `manturovNikonovHom n k 1 t s` is not injective. -/
theorem not_injective_manturovNikonovHom_one {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) {R : Type*}
    [CommRing R] (t s : Rˣ) :
    ¬ Function.Injective (manturovNikonovHom n k 1 t s) := fun hinj ↦
  pureFullTwist_inv_ne_one hn
    (hinj ((manturovNikonovHom_pureFullTwist_inv_one n k t s).trans (map_one _).symm))

/-- For every `1 ≤ n` and every strand `k : Fin (n + 1)`, `manturovNikonovUniversalHom n k 1` is
not injective. -/
theorem not_injective_manturovNikonovUniversalHom_one {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    ¬ Function.Injective (manturovNikonovUniversalHom n k 1) :=
  not_injective_manturovNikonovHom_one hn k _ _

/-- **Theorem 2 (`arXiv:2603.26851v1`, General Commutative Ring Form)**: for every positive even
integer $n = 2m$ (`1 ≤ m`), every strand `k : Fin (2 * m + 1)`, and every commutative ring `R` with
units `t s : Rˣ`, `manturovNikonovHom (2 * m) k 1 t s` is not injective. -/
theorem not_injective_manturovNikonovHom_even_one {m : ℕ} (hm : 1 ≤ m) (k : Fin (2 * m + 1))
    {R : Type*} [CommRing R] (t s : Rˣ) :
    ¬ Function.Injective (manturovNikonovHom (2 * m) k 1 t s) :=
  not_injective_manturovNikonovHom_one (by omega) k t s

/-- **Theorem 2 (`arXiv:2603.26851v1`, `main.tex` lines 125–127)**: for every positive even integer
$n = 2m$ (`1 ≤ m`) and every strand `k : Fin (2 * m + 1)`, the Manturov–Nikonov homomorphism
`manturovNikonovUniversalHom (2 * m) k 1` over $\mathbb{Z}[t^{\pm 1}, s^{\pm 1}]$ is not injective.
-/
theorem not_injective_manturovNikonovUniversalHom_even_one {m : ℕ} (hm : 1 ≤ m)
    (k : Fin (2 * m + 1)) :
    ¬ Function.Injective (manturovNikonovUniversalHom (2 * m) k 1) :=
  not_injective_manturovNikonovUniversalHom_one (by omega) k

/-- `Even n` corollary of Theorem 2: for every positive even integer `n` (`Even n`, `1 ≤ n`) and
every `k : Fin (n + 1)`, `manturovNikonovUniversalHom n k 1` is not injective. -/
theorem not_injective_manturovNikonovUniversalHom_of_even {n : ℕ} (heven : Even n) (hn : 1 ≤ n)
    (k : Fin (n + 1)) :
    ¬ Function.Injective (manturovNikonovUniversalHom n k 1) := by
  revert k
  obtain ⟨m, rfl⟩ := heven
  rw [← two_mul] at hn ⊢
  exact not_injective_manturovNikonovUniversalHom_even_one (by omega)

/-- Sharpness of `1 ≤ n` in Theorem 2: at `n = 0` (`m = 0`), `BraidGroup.pureSubgroup 1` is trivial
and `manturovNikonovUniversalHom 0 0 1` is injective. -/
theorem injective_manturovNikonovUniversalHom_zero :
    Function.Injective (manturovNikonovUniversalHom 0 0 1) := fun p q _ ↦
  Subtype.ext ((BraidGroup.eq_one_of_le_one le_rfl p.1).trans
    (BraidGroup.eq_one_of_le_one le_rfl q.1).symm)

/-- Determinant of `manturovNikonovHom (2 * m) (BraidGroup.strand i) 1 t s` on the pure braid
`(sigma i)⁻¹ ^ (2 * m) ∈ PB_{2m+1}` (`1 ≤ m`) equals `t ^ (m * (2 * m - 1))` over any commutative
ring `R` (`README.md#formalization-notes`, Item 1). -/
theorem det_manturovNikonovHom_sigma_inv_even_pow {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m))
    {R : Type*} [CommRing R] (t s : Rˣ) :
    Matrix.GeneralLinearGroup.det
        (manturovNikonovHom (2 * m) (BraidGroup.strand i) 1 t s
          ⟨(BraidGroup.sigma (n := 2 * m + 1) i)⁻¹ ^ (2 * m),
            sigma_inv_even_pow_mem_pureSubgroup i m⟩) =
      t ^ (m * (2 * m - 1)) := by
  rw [manturovNikonovHom_apply, pureVirtualCoveringHom_apply, strandProjHom_sigma_inv_even_pow,
    virtualCoveringHom_one_eq_ofCylindrical, map_pow, map_mul,
    VirtualCylindricalBraidGroup.ofCylindrical_zeta, map_pow, map_mul, mnLinearRep_zeta,
    map_pow, map_mul, det_cyclicShiftGL R (by omega : 1 ≤ 2 * m),
    det_mnLinearRep_ofCylindrical_deltaC, ← mul_pow, neg_one_mul, neg_neg, ← pow_mul, Nat.mul_comm]

/-- Universal determinant formula $\det((\rho \circ f_1 \circ p_k)(\sigma_k^{-2m})) =
t^{m(2m -
1)}$ (`README.md#formalization-notes`, Item 1) over `LaurentPolynomial.BivariateLaurent ℤ` (`1 ≤
m`). -/
theorem det_manturovNikonovUniversalHom_sigma_inv_even_pow {m : ℕ} (hm : 1 ≤ m)
    (i : Fin (2 * m)) :
    Matrix.GeneralLinearGroup.det
        (manturovNikonovUniversalHom (2 * m) (BraidGroup.strand i) 1
          ⟨(BraidGroup.sigma (n := 2 * m + 1) i)⁻¹ ^ (2 * m),
            sigma_inv_even_pow_mem_pureSubgroup i m⟩) =
      LaurentPolynomial.varXUnit ℤ ^ (m * (2 * m - 1)) :=
  det_manturovNikonovHom_sigma_inv_even_pow hm i _ _

/-- **Proof-Witness Refutation (`README.md#formalization-notes`, Item 1, `main.tex` line 129)**: for
every `1 ≤ m` and
every generator index `i : Fin (2 * m)`, the candidate pure braid $\beta = \sigma_i^{-2m} \in
PB_{2m+1}$ does **not** lie in the kernel of `manturovNikonovUniversalHom (2 * m) (strand i) 1`. -/
theorem sigma_inv_even_pow_not_mem_ker_manturovNikonovUniversalHom {m : ℕ} (hm : 1 ≤ m)
    (i : Fin (2 * m)) :
    manturovNikonovUniversalHom (2 * m) (BraidGroup.strand i) 1
        ⟨(BraidGroup.sigma (n := 2 * m + 1) i)⁻¹ ^ (2 * m),
          sigma_inv_even_pow_mem_pureSubgroup i m⟩ ≠ 1 := fun h1 ↦ by
  have hdet := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin (2 * m)) (LaurentPolynomial.BivariateLaurent ℤ) ↦
      ((Matrix.GeneralLinearGroup.det g : (LaurentPolynomial.BivariateLaurent ℤ)ˣ) :
        LaurentPolynomial.BivariateLaurent ℤ)) h1
  rw [det_manturovNikonovUniversalHom_sigma_inv_even_pow hm i, map_one, Units.val_pow_eq_pow_val,
    Units.val_one, LaurentPolynomial.varXUnit_val, LaurentPolynomial.varX_pow,
    ← LaurentPolynomial.monomial_zero_zero (S := ℤ)] at hdet
  have hexp := ((LaurentPolynomial.monomial_inj (S := ℤ)).mp hdet).1
  have hpos : 0 < m * (2 * m - 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- Explicit $2 \times 2$ matrix entries of $(\rho \circ f_1 \circ p_1)(\sigma_1^{-2})$ at $m = 1$,
$n = 2$, $i = 0$ (`README.md#formalization-notes`, Item 1): the matrix is
$\begin{pmatrix} 1 & 0 \\ 1 - t & t
\end{pmatrix}$ over `LaurentPolynomial.BivariateLaurent ℤ`. -/
theorem manturovNikonovUniversalHom_sigma_inv_sq_two_entries :
    let M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial.BivariateLaurent ℤ) :=
      (manturovNikonovUniversalHom 2 0 1
        ⟨(BraidGroup.sigma (n := 3) 0)⁻¹ ^ 2,
          sigma_inv_even_pow_mem_pureSubgroup (n := 2) 0 1⟩ :
        Matrix (Fin 2) (Fin 2) (LaurentPolynomial.BivariateLaurent ℤ))
    M 0 0 = 1 ∧ M 0 1 = 0 ∧
      M 1 0 = 1 - LaurentPolynomial.varX ℤ ∧ M 1 1 = LaurentPolynomial.varX ℤ := by
  intro M
  have hs0 : (0 : Fin 3) = BraidGroup.strand (n := 3) (0 : Fin 2) :=
    Fin.ext (BraidGroup.val_strand (n := 3) (0 : Fin 2)).symm
  have hM : M = cyclicShiftMatrix (LaurentPolynomial.BivariateLaurent ℤ) 2 *
      burauMatrix (LaurentPolynomial.varX ℤ) 0 := by
    dsimp only [M]
    rw [hs0, manturovNikonovUniversalHom_apply, pureVirtualCoveringHom_apply,
      strandProjHom_sigma_inv_even_pow 2 0 1, pow_one, virtualCoveringHom_one_eq_ofCylindrical,
      map_mul, VirtualCylindricalBraidGroup.ofCylindrical_zeta, CylindricalBraidGroup.deltaC_two,
      VirtualCylindricalBraidGroup.ofCylindrical_sigma, map_mul, mnUniversalLinearRep_zeta,
      mnUniversalLinearRep_sigma, Units.val_mul, coe_cyclicShiftGL, coe_burauGL,
      LaurentPolynomial.varXUnit_val]
  have hc0 : BraidGroup.cyclicShiftPerm 2 0 = 1 := Fin.ext (by simp)
  have hc1 : BraidGroup.cyclicShiftPerm 2 1 = 0 := Fin.ext (by simp)
  have u0 : (0 : Fin 2) = BraidGroup.strand (0 : Fin 1) :=
    Fin.ext (BraidGroup.val_strand (n := 2) 0).symm
  have u1 : (1 : Fin 2) = BraidGroup.strandSucc (0 : Fin 1) :=
    Fin.ext (BraidGroup.val_strandSucc (n := 2) 0).symm
  have hrow0 : ∀ b : Fin 2, M 0 b = burauMatrix (LaurentPolynomial.varX ℤ) 0 1 b := fun b ↦ by
    rw [hM, Matrix.mul_apply, Fin.sum_univ_two, cyclicShiftMatrix_apply, cyclicShiftMatrix_apply,
      hc0, ite_eq_right Fin.zero_ne_one, ite_eq_left rfl, zero_mul, one_mul, zero_add]
  have hrow1 : ∀ b : Fin 2, M 1 b = burauMatrix (LaurentPolynomial.varX ℤ) 0 0 b := fun b ↦ by
    rw [hM, Matrix.mul_apply, Fin.sum_univ_two, cyclicShiftMatrix_apply, cyclicShiftMatrix_apply,
      hc1, ite_eq_left rfl, ite_eq_right Fin.zero_ne_one.symm, one_mul, zero_mul, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrow0 0, u1, u0, burauMatrix_apply_strandSucc_strand]
  · rw [hrow0 1, u1, burauMatrix_apply_strandSucc_strandSucc]
  · rw [hrow1 0, u0, burauMatrix_apply_strand_strand]
  · rw [hrow1 1, u0, u1, burauMatrix_apply_strand_strandSucc]

/-- Concrete $m = 1, n = 2, i = 0$ counterexample (`README.md#formalization-notes`, Item 1):
$\sigma_1^{-2} \in PB_3$
does not lie in the kernel of `manturovNikonovUniversalHom 2 0 1`. -/
theorem sigma_inv_sq_not_mem_ker_manturovNikonovUniversalHom_two :
    manturovNikonovUniversalHom 2 0 1
        ⟨(BraidGroup.sigma (n := 3) 0)⁻¹ ^ 2,
          sigma_inv_even_pow_mem_pureSubgroup (n := 2) 0 1⟩ ≠ 1 := by
  have hs0 : (0 : Fin 3) = BraidGroup.strand (n := 3) (0 : Fin 2) :=
    Fin.ext (BraidGroup.val_strand (n := 3) (0 : Fin 2)).symm
  rw [hs0]
  exact sigma_inv_even_pow_not_mem_ker_manturovNikonovUniversalHom (m := 1) le_rfl 0

end TheoremTwoAndErrata

/-! ### 5. Concrete Intended-Domain Non-Vacuity Specializations -/

section ConcreteSpecializations

/-- Concrete intended-domain specialization of Theorem 1 at `n = 5`, `k = Fin.last 5` ($p_6 :
PB_6 \to CPB_5$), and covering degree `d = 2`: `bigelowMNLift 5 (Fin.last 5) le_rfl` is a
nontrivial pure braid in the kernel of `manturovNikonovUniversalHom 5 (Fin.last 5) 2`, and
`manturovNikonovUniversalHom 5 (Fin.last 5) 2` is not injective. -/
theorem theorem_one_specialization_five_last_two :
    bigelowMNLift 5 (Fin.last 5) le_rfl ≠ 1 ∧
      manturovNikonovUniversalHom 5 (Fin.last 5) 2 (bigelowMNLift 5 (Fin.last 5) le_rfl) = 1 ∧
      ¬ Function.Injective (manturovNikonovUniversalHom 5 (Fin.last 5) 2) :=
  ⟨bigelowMNLift_ne_one 5 (Fin.last 5) le_rfl,
    manturovNikonovUniversalHom_bigelowMNLift 5 (Fin.last 5) le_rfl 2,
    not_injective_manturovNikonovUniversalHom_of_five_le (Fin.last 5) le_rfl 2⟩

/-- Concrete intended-domain specialization of Theorem 2 at `m = 1` (`n = 2`), `k = 0` ($p_1 :
PB_3 \to CPB_2$), and `d = 1`: `(BraidGroup.pureFullTwist 3)⁻¹` is a nontrivial pure braid in the
kernel of `manturovNikonovUniversalHom 2 0 1`, and `manturovNikonovUniversalHom 2 0 1` is not
injective. -/
theorem theorem_two_specialization_two_zero_one :
    (BraidGroup.pureFullTwist 3)⁻¹ ≠ 1 ∧
      manturovNikonovUniversalHom 2 0 1 (BraidGroup.pureFullTwist 3)⁻¹ = 1 ∧
      ¬ Function.Injective (manturovNikonovUniversalHom 2 0 1) :=
  ⟨pureFullTwist_inv_ne_one (n := 2) (by decide),
    manturovNikonovUniversalHom_pureFullTwist_inv_one 2 0,
    not_injective_manturovNikonovUniversalHom_even_one (m := 1) le_rfl 0⟩

end ConcreteSpecializations

end Papers.arxiv_2603_26851
