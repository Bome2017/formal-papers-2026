module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Jun Ge and Zixiang Xu,
   "The sharp asymptotic density of zero-sum-free spherical sets", arXiv:2607.05099 (v2),
   https://arxiv.org/abs/2607.05099v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2607_05099.Defs

/-!
# The Normalized $H_4$ Root System and Antipodal Line Enumeration

Formalizes the explicit 120-vector normalized $H_4$ root system $\Phi = \Phi_1 \cup \Phi_2 \cup
\Phi_3 \subseteq \mathbb{S}^3 \subseteq \mathbb{R}^4$, exact $\mathbb{Z}[\varphi]$ coordinate
arithmetic (`QuadraticAlgebra ℤ 1 1`), and the `60` antipodal lines $\mathcal{L}$ (`h4Lines`)
indexed by `Fin 60` (`lineVec`, `h4Line`) for Hong-Jun Ge and Zixiang Xu, *The sharp asymptotic
density of zero-sum-free spherical sets* (`arXiv:2607.05099v2`).

## Main declarations

* `Papers.arxiv_2607_05099.ZPhi`, `Papers.arxiv_2607_05099.zphiToReal`,
  `Papers.arxiv_2607_05099.zphiToReal_injective`,
  `Papers.arxiv_2607_05099.zphiVecToHalfSpace`: exact ring $\mathbb{Z}[\varphi]$ and its
  injective half-scaled embedding into `EuclideanSpace ℝ (Fin 4)`.
* `Papers.arxiv_2607_05099.h4Roots1`, `Papers.arxiv_2607_05099.h4Roots2`,
  `Papers.arxiv_2607_05099.h4Roots3`, `Papers.arxiv_2607_05099.h4Roots`,
  `Papers.arxiv_2607_05099.ncard_h4Roots`: the explicit normalized $H_4$ root configuration
  $\Phi = \Phi_1 \cup \Phi_2 \cup \Phi_3$ of size $8 + 16 + 96 = 120$ on $\mathbb{S}^3$.
* `Papers.arxiv_2607_05099.lineRepZ`, `Papers.arxiv_2607_05099.findLineZ`,
  `Papers.arxiv_2607_05099.lineVec`, `Papers.arxiv_2607_05099.h4Line`,
  `Papers.arxiv_2607_05099.h4Lines`, `Papers.arxiv_2607_05099.h4LineEquiv`,
  `Papers.arxiv_2607_05099.ncard_h4Lines`, `Papers.arxiv_2607_05099.rootsOfLines`:
  canonical indexing of the `60` antipodal lines $\mathcal{L}$ by `Fin 60` and roots on a
  subfamily of lines.

## Source correspondence

* `v2v2.tex` (`arXiv:2607.05099v2`):
  - Section 3 ($\Phi_1, \Phi_2, \Phi_3, \Phi, \mathcal{L}$) and Appendix A (exact
    $\mathbb{Q}(\sqrt{5})$ coordinates): `h4Roots1`, `h4Roots2`, `h4Roots3`, `h4Roots`,
    `ncard_h4Roots`, `h4Lines`, `ncard_h4Lines`, `rootsOfLines`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_05099

open Equiv Metric Set
open scoped InnerProductSpace

/-! ### 1. Exact $\mathbb{Z}[\varphi]$ Coordinate Arithmetic -/

section ZPhiRing

/-- Exact coordinate ring $\mathbb{Z}[\varphi]$ modeled as `QuadraticAlgebra ℤ 1 1`. -/
abbrev ZPhi : Type := QuadraticAlgebra ℤ 1 1

/-- The golden ratio element $\varphi \in \mathbb{Z}[\varphi]$. -/
@[expose] def zphiPhi : ZPhi := QuadraticAlgebra.omega

/-- The inverse golden ratio element $\varphi^{-1} = \varphi - 1 \in \mathbb{Z}[\varphi]$. -/
@[expose] def zphiPhiInv : ZPhi := ⟨-1, 1⟩

private lemma goldenRatio_mul_self :
    Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
  rw [← sq]
  exact Real.goldenRatio_sq

/-- Ring homomorphism embedding `ZPhi` into `ℝ` via `ω ↦ Real.goldenRatio`. -/
noncomputable def zphiToReal : ZPhi →+* ℝ :=
  (QuadraticAlgebra.lift (R := ℤ) (A := ℝ)
    ⟨Real.goldenRatio, by
      simp only [zsmul_eq_mul, Int.cast_one, one_mul]
      exact (add_comm Real.goldenRatio 1) ▸ goldenRatio_mul_self⟩).toRingHom

/-- Definitional unfolding of `zphiToReal`. -/
theorem zphiToReal_def :
    zphiToReal =
      (QuadraticAlgebra.lift (R := ℤ) (A := ℝ)
        ⟨Real.goldenRatio, by
          simp only [zsmul_eq_mul, Int.cast_one, one_mul]
          exact (add_comm Real.goldenRatio 1) ▸ goldenRatio_mul_self⟩).toRingHom := by
  rfl

/-- Evaluation of `zphiToReal` on `⟨a, b⟩`. -/
@[simp, grind =]
theorem zphiToReal_mk (a b : ℤ) :
    zphiToReal ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * Real.goldenRatio := by
  rw [zphiToReal_def]
  simp

/-- Evaluation of `zphiToReal` on `zphiPhi`. -/
@[simp]
theorem zphiToReal_zphiPhi : zphiToReal zphiPhi = Real.goldenRatio := by
  rw [zphiPhi, show (QuadraticAlgebra.omega : ZPhi) = ⟨0, 1⟩ from rfl, zphiToReal_mk]
  simp

/-- Evaluation of `zphiToReal` on `zphiPhiInv`. -/
@[simp]
theorem zphiToReal_zphiPhiInv : zphiToReal zphiPhiInv = Real.goldenRatio⁻¹ := by
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio, Real.one_sub_goldenConj.symm]
    ring
  rw [zphiPhiInv, zphiToReal_mk, hinv]
  push_cast
  ring

/-- Injectivity of `zphiToReal` from irrationality of `Real.goldenRatio`. -/
theorem zphiToReal_injective : Function.Injective zphiToReal := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [show z = ⟨z.re, z.im⟩ from (QuadraticAlgebra.mk_eta z).symm, zphiToReal_mk] at hz
  have him : z.im = 0 := by
    by_contra hne
    have hirr := Real.goldenRatio_irrational
    have heq : Real.goldenRatio = ((-z.re : ℚ) / (z.im : ℚ) : ℚ) := by
      have hneR : (z.im : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
      push_cast
      exact (eq_div_iff hneR).mpr (by linarith)
    exact hirr ⟨(-z.re : ℚ) / (z.im : ℚ), heq.symm⟩
  have hre : z.re = 0 := by
    simp only [him, Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at hz
    exact hz
  ext <;> simp [hre, him]

/-- Equality of `zphiToReal` values reduces to equality in `ZPhi`. -/
@[simp]
theorem zphiToReal_inj {z w : ZPhi} : zphiToReal z = zphiToReal w ↔ z = w :=
  zphiToReal_injective.eq_iff

/-- Dot product of two `Fin 4 → ZPhi` vectors. -/
@[expose] def dotZPhi (u v : Fin 4 → ZPhi) : ZPhi :=
  ∑ i : Fin 4, u i * v i

/-- Definitional unfolding of `dotZPhi`. -/
theorem dotZPhi_def (u v : Fin 4 → ZPhi) : dotZPhi u v = ∑ i : Fin 4, u i * v i := by
  rfl

/-- Half-scaled embedding of `Fin 4 → ZPhi` into `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def zphiVecToHalfSpace (v : Fin 4 → ZPhi) : EuclideanSpace ℝ (Fin 4) :=
  (1 / 2 : ℝ) • WithLp.toLp 2 (fun i ↦ zphiToReal (v i))

/-- Definitional unfolding of `zphiVecToHalfSpace`. -/
theorem zphiVecToHalfSpace_def (v : Fin 4 → ZPhi) :
    zphiVecToHalfSpace v = (1 / 2 : ℝ) • WithLp.toLp 2 (fun i ↦ zphiToReal (v i)) := by
  rfl

/-- Coordinate evaluation of `zphiVecToHalfSpace v`. -/
@[simp, grind =]
theorem zphiVecToHalfSpace_apply (v : Fin 4 → ZPhi) (i : Fin 4) :
    zphiVecToHalfSpace v i = zphiToReal (v i) / 2 := by
  simp [zphiVecToHalfSpace_def, div_eq_inv_mul]

/-- `zphiVecToHalfSpace` commutes with negation. -/
@[simp]
theorem zphiVecToHalfSpace_neg (v : Fin 4 → ZPhi) :
    zphiVecToHalfSpace (-v) = -zphiVecToHalfSpace v := by
  ext i
  simp [neg_div]

/-- `zphiVecToHalfSpace` commutes with addition. -/
@[simp]
theorem zphiVecToHalfSpace_add (u v : Fin 4 → ZPhi) :
    zphiVecToHalfSpace (u + v) = zphiVecToHalfSpace u + zphiVecToHalfSpace v := by
  ext i
  simp [add_div]

/-- `zphiVecToHalfSpace` commutes with subtraction. -/
@[simp]
theorem zphiVecToHalfSpace_sub (u v : Fin 4 → ZPhi) :
    zphiVecToHalfSpace (u - v) = zphiVecToHalfSpace u - zphiVecToHalfSpace v := by
  ext i
  simp [sub_div]

/-- `zphiVecToHalfSpace` commutes with `ZPhi`-scaling. -/
@[simp]
theorem zphiVecToHalfSpace_smul (c : ZPhi) (v : Fin 4 → ZPhi) :
    zphiVecToHalfSpace (fun i ↦ c * v i) = zphiToReal c • zphiVecToHalfSpace v := by
  ext i
  simp [mul_div_assoc]

/-- Injectivity of `zphiVecToHalfSpace`. -/
theorem zphiVecToHalfSpace_injective : Function.Injective zphiVecToHalfSpace := by
  intro u v h
  funext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x i) h
  simp only [zphiVecToHalfSpace_apply] at hi
  exact zphiToReal_injective (by linarith)

/-- Exact inner product formula for `zphiVecToHalfSpace`. -/
theorem inner_zphiVecToHalfSpace (u v : Fin 4 → ZPhi) :
    ⟪zphiVecToHalfSpace u, zphiVecToHalfSpace v⟫_ℝ = zphiToReal (dotZPhi u v) / 4 := by
  rw [PiLp.inner_apply, dotZPhi_def, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [zphiVecToHalfSpace_apply, RCLike.inner_apply, conj_trivial, map_mul]
  ring

/-- Norm-squared formula for `zphiVecToHalfSpace`. -/
theorem norm_sq_zphiVecToHalfSpace (v : Fin 4 → ZPhi) :
    ‖zphiVecToHalfSpace v‖ ^ 2 = zphiToReal (dotZPhi v v) / 4 := by
  rw [← real_inner_self_eq_norm_sq, inner_zphiVecToHalfSpace]

end ZPhiRing

/-! ### 2. The Normalized $H_4$ Root System $\Phi = \Phi_1 \cup \Phi_2 \cup \Phi_3$ -/

section RootSystem

/-- Base coordinate vector `(0, ±1, ±φ, ±φ⁻¹) / 2` before applying $\mathrm{Alt}_4$. -/
noncomputable def h4Phi3Base (b₁ b₂ b₃ : Bool) : EuclideanSpace ℝ (Fin 4) :=
  (1 / 2 : ℝ) • WithLp.toLp 2
    ![0,
      if b₁ then (1 : ℝ) else -1,
      (if b₂ then (1 : ℝ) else -1) * Real.goldenRatio,
      (if b₃ then (1 : ℝ) else -1) * Real.goldenRatio⁻¹]

/-- Part $\Phi_1 \subseteq \mathbb{S}^3$ consisting of the `8` signed standard basis vectors. -/
def h4Roots1 : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  { v | ∃ (i : Fin 4) (s : Bool),
    (v : EuclideanSpace ℝ (Fin 4)) = (if s then (1 : ℝ) else -1) • EuclideanSpace.single i 1 }

/-- Part $\Phi_2 \subseteq \mathbb{S}^3$ consisting of the `16` half-integer vectors
$\frac{1}{2}(\varepsilon_1, \varepsilon_2, \varepsilon_3, \varepsilon_4)$. -/
def h4Roots2 : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  { v | ∃ ε : Fin 4 → Bool,
    (v : EuclideanSpace ℝ (Fin 4)) =
      (1 / 2 : ℝ) • WithLp.toLp 2 (fun i ↦ if ε i then (1 : ℝ) else -1) }

/-- Part $\Phi_3 \subseteq \mathbb{S}^3$ consisting of the `96` golden-ratio coordinate permutations
$\frac{1}{2}\tau(0, \pm 1, \pm \varphi, \pm \varphi^{-1})$ with $\tau \in \mathrm{Alt}_4$. -/
def h4Roots3 : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  { v | ∃ (τ : alternatingGroup (Fin 4)) (b₁ b₂ b₃ : Bool),
    (v : EuclideanSpace ℝ (Fin 4)) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ τ.1 (h4Phi3Base b₁ b₂ b₃) }

/-- The complete normalized $H_4$ root system $\Phi = \Phi_1 \cup \Phi_2 \cup \Phi_3 \subseteq
\mathbb{S}^3$. -/
def h4Roots : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  h4Roots1 ∪ h4Roots2 ∪ h4Roots3

/-- Membership in `h4Roots`. -/
theorem mem_h4Roots_iff {v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    v ∈ h4Roots ↔ v ∈ h4Roots1 ∨ v ∈ h4Roots2 ∨ v ∈ h4Roots3 := by
  simp [h4Roots, or_assoc]

/-- Negation preserves `h4Roots1`. -/
theorem neg_mem_h4Roots1 {v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hv : v ∈ h4Roots1) :
    -v ∈ h4Roots1 := by
  rcases hv with ⟨i, s, hs⟩
  refine ⟨i, !s, ?_⟩
  simp only [coe_neg_sphere, hs]
  cases s <;> simp

/-- Negation preserves `h4Roots2`. -/
theorem neg_mem_h4Roots2 {v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hv : v ∈ h4Roots2) :
    -v ∈ h4Roots2 := by
  rcases hv with ⟨ε, hε⟩
  refine ⟨fun i ↦ !(ε i), ?_⟩
  ext j
  simp only [coe_neg_sphere, hε, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  rcases Bool.dichotomy (ε j) with h | h <;> simp [h]

/-- Negation preserves `h4Roots3`. -/
theorem neg_mem_h4Roots3 {v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hv : v ∈ h4Roots3) :
    -v ∈ h4Roots3 := by
  rcases hv with ⟨τ, b₁, b₂, b₃, hτ⟩
  refine ⟨τ, !b₁, !b₂, !b₃, ?_⟩
  simp only [coe_neg_sphere, hτ, ← map_neg]
  congr 1
  ext i
  fin_cases i
  · simp [h4Phi3Base]
  · cases b₁ <;> simp [h4Phi3Base]
  · cases b₂ <;> simp [h4Phi3Base]
  · cases b₃ <;> simp [h4Phi3Base]

/-- Antipodal negation preserves `h4Roots`. -/
theorem neg_mem_h4Roots {v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hv : v ∈ h4Roots) :
    -v ∈ h4Roots := by
  rcases hv with (hv | hv) | hv
  · exact Or.inl (Or.inl (neg_mem_h4Roots1 hv))
  · exact Or.inl (Or.inr (neg_mem_h4Roots2 hv))
  · exact Or.inr (neg_mem_h4Roots3 hv)

/-- Antipodal negation preserves and reflects `h4Roots`. -/
@[simp]
theorem neg_mem_h4Roots_iff {v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    -v ∈ h4Roots ↔ v ∈ h4Roots :=
  ⟨fun h ↦ neg_neg v ▸ neg_mem_h4Roots h, neg_mem_h4Roots⟩

/-- `h4Roots` is nonempty. -/
theorem h4Roots_nonempty : h4Roots.Nonempty := by
  refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, Or.inl (Or.inl ⟨0, true, by simp⟩)⟩

end RootSystem

/-! ### 3. Explicit `Fin 60` Line Enumeration and `O(1)` Lookup -/

section LineEnumeration

/-- Explicit list of the `12` even coordinate permutations in $\mathrm{Alt}_4$. -/
@[expose] def alt4List : List (Fin 4 → Fin 4) :=
  [ ![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2],
    ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 3, 2, 0],
    ![2, 0, 1, 3], ![2, 1, 3, 0], ![2, 3, 0, 1],
    ![3, 0, 2, 1], ![3, 1, 0, 2], ![3, 2, 1, 0] ]

/-- Forward function of the `t`-th even permutation in $\mathrm{Alt}_4$. -/
@[expose] def alt4Fun (t : Fin 12) : Fin 4 → Fin 4 :=
  alt4List[t.1]'(by exact t.2)

/-- Inverse function of the `t`-th even permutation in $\mathrm{Alt}_4$. -/
@[expose] def alt4InvFun (t : Fin 12) (i : Fin 4) : Fin 4 :=
  ((List.finRange 4).find? fun j ↦ alt4Fun t j == i).getD 0

/-- Left-inverse identity for `alt4Fun` and `alt4InvFun`. -/
theorem alt4_left_inv (t : Fin 12) (i : Fin 4) : alt4InvFun t (alt4Fun t i) = i := by
  revert t i
  decide

/-- Right-inverse identity for `alt4Fun` and `alt4InvFun`. -/
theorem alt4_right_inv (t : Fin 12) (i : Fin 4) : alt4Fun t (alt4InvFun t i) = i := by
  revert t i
  decide

/-- The `t`-th even permutation in `Equiv.Perm (Fin 4)`. -/
@[expose] def alt4Perm (t : Fin 12) : Equiv.Perm (Fin 4) :=
  ⟨alt4Fun t, alt4InvFun t, alt4_left_inv t, alt4_right_inv t⟩

/-- Every `alt4Perm t` lies in `alternatingGroup (Fin 4)`. -/
theorem alt4Perm_mem (t : Fin 12) : alt4Perm t ∈ alternatingGroup (Fin 4) := by
  have hcheck : ∀ t : Fin 12, Equiv.Perm.sign (alt4Perm t) = 1 := by
    decide
  exact Equiv.Perm.mem_alternatingGroup.mpr (hcheck t)

private lemma mem_alternatingGroup_iff_exists_alt4Perm (τ : Equiv.Perm (Fin 4)) :
    τ ∈ alternatingGroup (Fin 4) ↔ ∃ t : Fin 12, τ = alt4Perm t := by
  constructor
  · intro hτ
    have hall : ∀ σ : Equiv.Perm (Fin 4),
        Equiv.Perm.sign σ = 1 → ∃ t : Fin 12, σ = alt4Perm t := by
      decide
    exact hall τ (Equiv.Perm.mem_alternatingGroup.mp hτ)
  · rintro ⟨t, rfl⟩
    exact alt4Perm_mem t

/-- Signed unit `1` or `-1` in `ZPhi`. -/
@[expose] def signZ (b : Bool) : ZPhi := if b then 1 else -1

/-- `ZPhi`-valued `Φ₃` root vector `(0, ±1, ±φ, ±φ⁻¹)` permuted by `alt4Perm t`. -/
@[expose] def phi3VecZ (t : Fin 12) (b₁ b₂ b₃ : Bool) : Fin 4 → ZPhi := fun i ↦
  let base : Fin 4 → ZPhi :=
    ![0, signZ b₁, if b₂ then zphiPhi else -zphiPhi, if b₃ then zphiPhiInv else -zphiPhiInv]
  base ((alt4Perm t).symm i)

/-- Canonical `ZPhi`-valued representative `2 * v` for each of the `60` antipodal lines in
$\mathcal{L}$, partitioned into `0..3` ($\Phi_1$), `4..11` ($\Phi_2$), and `12..59` ($\Phi_3$). -/
@[expose] def lineRepZ (idx : Fin 60) : Fin 4 → ZPhi :=
  if idx.1 < 4 then
    fun i ↦ if i.1 = idx.1 then 2 else 0
  else if idx.1 < 12 then
    let k := idx.1 - 4
    let b1 := k / 4 == 0
    let b2 := (k / 2) % 2 == 0
    let b3 := k % 2 == 0
    ![1, signZ b1, signZ b2, signZ b3]
  else
    let k := idx.1 - 12
    let t : Fin 12 := ⟨k / 4, by omega⟩
    let b2 := (k / 2) % 2 == 0
    let b3 := k % 2 == 0
    phi3VecZ t true b2 b3

/-- Definitional unfolding of `lineRepZ`. -/
theorem lineRepZ_def (idx : Fin 60) :
    lineRepZ idx =
      if idx.1 < 4 then
        fun i ↦ if i.1 = idx.1 then 2 else 0
      else if idx.1 < 12 then
        let k := idx.1 - 4
        ![1, signZ (k / 4 == 0), signZ ((k / 2) % 2 == 0), signZ (k % 2 == 0)]
      else
        let k := idx.1 - 12
        phi3VecZ ⟨k / 4, by have := idx.2; omega⟩ true ((k / 2) % 2 == 0) (k % 2 == 0) := by
  unfold lineRepZ
  split_ifs <;> rfl

/-- Unit sphere self-dot-product identity `dotZPhi (lineRepZ i) (lineRepZ i) = 4`. -/
theorem dotZPhi_lineRepZ_self (i : Fin 60) : dotZPhi (lineRepZ i) (lineRepZ i) = 4 := by
  revert i
  decide

/-- Index of an even permutation `(p0, p1, p2, p3)` in `alt4List`, if present. -/
@[expose] def findAlt4Idx (p0 p1 p2 p3 : Fin 4) : Option (Fin 12) :=
  (List.finRange 12).find? fun t ↦
    alt4Fun t 0 == p0 && alt4Fun t 1 == p1 && alt4Fun t 2 == p2 && alt4Fun t 3 == p3

/-- Coordinate position and sign of `±x` in a vector `v : Fin 4 → ZPhi`, if present. -/
@[expose] def findValPos (v : Fin 4 → ZPhi) (x : ZPhi) : Option (Fin 4 × Bool) :=
  if v 0 == x then some (0, true)
  else if v 0 == -x then some (0, false)
  else if v 1 == x then some (1, true)
  else if v 1 == -x then some (1, false)
  else if v 2 == x then some (2, true)
  else if v 2 == -x then some (2, false)
  else if v 3 == x then some (3, true)
  else if v 3 == -x then some (3, false)
  else none

/-- Constant-time lookup assigning to any signed $\Phi$-vector `2 * x` its line index in `Fin 60`
and sign bit relative to `lineRepZ`. -/
@[expose] def findLineZ (v : Fin 4 → ZPhi) : Option (Fin 60 × Bool) :=
  match findValPos v 2 with
  | some (k, s) =>
    let w := if s then v else -v
    let idx : Fin 60 := ⟨k.1, by omega⟩
    if w == lineRepZ idx then some (idx, s) else none
  | none =>
    if (v 0 == 1 || v 0 == -1) && (v 1 == 1 || v 1 == -1) &&
        (v 2 == 1 || v 2 == -1) && (v 3 == 1 || v 3 == -1) then
      let s := v 0 == 1
      let w := if s then v else -v
      let b1 := if w 1 == 1 then 0 else 4
      let b2 := if w 2 == 1 then 0 else 2
      let b3 := if w 3 == 1 then 0 else 1
      let idx : Fin 60 := ⟨4 + b1 + b2 + b3, by dsimp [b1, b2, b3]; split_ifs <;> omega⟩
      if w == lineRepZ idx then some (idx, s) else none
    else
      match findValPos v 1 with
      | some (p1, s) =>
        let w := if s then v else -v
        match findValPos w 0, findValPos w zphiPhi, findValPos w zphiPhiInv with
        | some (p0, _), some (p2, b2), some (p3, b3) =>
          match findAlt4Idx p0 p1 p2 p3 with
          | some t =>
            let idx : Fin 60 :=
              ⟨12 + 4 * t.1 + (if b2 then 0 else 2) + (if b3 then 0 else 1), by
                split_ifs <;> omega⟩
            if w == lineRepZ idx then some (idx, s) else none
          | none => none
        | _, _, _ => none
      | none => none

private lemma findLineZ_lineRepZ (i : Fin 60) :
    findLineZ (lineRepZ i) = some (i, true) := by
  revert i
  decide

private lemma findLineZ_neg_lineRepZ (i : Fin 60) :
    findLineZ (-lineRepZ i) = some (i, false) := by
  revert i
  decide

/-- Injectivity of `lineRepZ`. -/
theorem lineRepZ_injective : Function.Injective lineRepZ := by
  intro i j h
  have hi := findLineZ_lineRepZ i
  have hj := findLineZ_lineRepZ j
  rw [h, hj] at hi
  exact (Prod.mk.inj (Option.some.inj hi)).1.symm

/-- No two lines have opposite canonical representatives `lineRepZ i = -lineRepZ j`. -/
theorem lineRepZ_ne_neg (i j : Fin 60) : lineRepZ i ≠ -lineRepZ j := by
  intro h
  have hi := findLineZ_lineRepZ i
  have hj := findLineZ_neg_lineRepZ j
  rw [h, hj] at hi
  have hbool : false = true := (Prod.mk.inj (Option.some.inj hi)).2
  cases hbool

/-- Unit sphere vector corresponding to `lineRepZ i`. -/
noncomputable def lineVec (i : Fin 60) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨zphiVecToHalfSpace (lineRepZ i), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖zphiVecToHalfSpace (lineRepZ i)‖ ^ 2 = 1 := by
      rw [norm_sq_zphiVecToHalfSpace, dotZPhi_lineRepZ_self, map_ofNat]
      norm_num
    nlinarith [norm_nonneg (zphiVecToHalfSpace (lineRepZ i))]⟩

/-- Coercion of `lineVec i` to `EuclideanSpace ℝ (Fin 4)`. -/
@[simp, grind =]
theorem coe_lineVec (i : Fin 60) :
    (lineVec i : EuclideanSpace ℝ (Fin 4)) = zphiVecToHalfSpace (lineRepZ i) := by
  rfl

/-- `lineVec` is injective on `Fin 60`. -/
theorem lineVec_injective : Function.Injective lineVec := fun _ _ h ↦
  lineRepZ_injective (zphiVecToHalfSpace_injective (congrArg Subtype.val h))

/-- Distinct canonical line representatives are never antipodal. -/
theorem lineVec_ne_neg (i j : Fin 60) : lineVec i ≠ -lineVec j := by
  intro h
  have hval : zphiVecToHalfSpace (lineRepZ i) = zphiVecToHalfSpace (-lineRepZ j) := by
    simpa [zphiVecToHalfSpace_neg] using congrArg Subtype.val h
  exact lineRepZ_ne_neg i j (zphiVecToHalfSpace_injective hval)

private lemma zphiVecToHalfSpace_phi3VecZ (t : Fin 12) (b₁ b₂ b₃ : Bool) :
    zphiVecToHalfSpace (phi3VecZ t b₁ b₂ b₃) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (alt4Perm t) (h4Phi3Base b₁ b₂ b₃) := by
  ext i
  rw [zphiVecToHalfSpace_apply, LinearIsometryEquiv.piLpCongrLeft_apply]
  change zphiToReal (phi3VecZ t b₁ b₂ b₃ i) / 2 = h4Phi3Base b₁ b₂ b₃ ((alt4Perm t).symm i)
  generalize hj : (alt4Perm t).symm i = j
  rw [phi3VecZ]
  dsimp only
  rw [hj]
  fin_cases j
  · simp [h4Phi3Base]
  · simp [h4Phi3Base, signZ]; cases b₁ <;> simp [neg_div]
  · simp [h4Phi3Base]; cases b₂ <;> simp [div_eq_inv_mul]
  · simp [h4Phi3Base]; cases b₃ <;> simp [div_eq_inv_mul]

private lemma lineRepZ_idx1 (k : Fin 4) :
    lineRepZ ⟨k.1, by omega⟩ = fun i ↦ if i = k then 2 else 0 := by
  revert k
  decide

private lemma lineRepZ_idx2 (a b c : Bool) :
    lineRepZ ⟨4 + (if a then 0 else 4) + (if b then 0 else 2) + (if c then 0 else 1), by
        split_ifs <;> omega⟩ =
      ![1, signZ a, signZ b, signZ c] := by
  revert a b c
  decide

private lemma lineRepZ_idx3 (t : Fin 12) (b₂ b₃ : Bool) :
    lineRepZ ⟨12 + 4 * t.1 + (if b₂ then 0 else 2) + (if b₃ then 0 else 1), by
        split_ifs <;> omega⟩ =
      phi3VecZ t true b₂ b₃ := by
  revert t b₂ b₃
  decide

/-- Every `lineVec i` lies in `h4Roots`. -/
theorem lineVec_mem_h4Roots (i : Fin 60) : lineVec i ∈ h4Roots := by
  rcases Nat.lt_or_ge i.1 4 with h1 | h1
  · refine Or.inl (Or.inl ⟨⟨i.1, h1⟩, true, ?_⟩)
    ext j
    simp only [coe_lineVec, zphiVecToHalfSpace_apply, lineRepZ, h1, ↓reduceIte,
      PiLp.single_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
    by_cases hij : j.1 = i.1
    · have hj : j = ⟨i.1, h1⟩ := Fin.ext hij
      simp [hj, show zphiToReal 2 = 2 from map_ofNat zphiToReal 2]
    · have hj : j ≠ ⟨i.1, h1⟩ := fun h ↦ hij (congrArg Fin.val h)
      simp [hij, hj]
  · rcases Nat.lt_or_ge i.1 12 with h2 | h2
    · refine Or.inl (Or.inr ⟨fun j ↦ match j.1 with
          | 0 => true
          | 1 => ((i.1 - 4) / 4 == 0)
          | 2 => (((i.1 - 4) / 2) % 2 == 0)
          | _ => ((i.1 - 4) % 2 == 0), ?_⟩)
      have hnot1 : ¬ i.1 < 4 := by omega
      ext j
      simp only [coe_lineVec, zphiVecToHalfSpace_apply, lineRepZ, hnot1, h2, ↓reduceIte]
      fin_cases j
      · simp
      · cases ((i.1 - 4) / 4 == 0) <;> simp [signZ, div_eq_inv_mul]
      · cases (((i.1 - 4) / 2) % 2 == 0) <;> simp [signZ, div_eq_inv_mul]
      · cases ((i.1 - 4) % 2 == 0) <;> simp [signZ, div_eq_inv_mul]
    · have hnot1 : ¬ i.1 < 4 := by omega
      have hnot2 : ¬ i.1 < 12 := by omega
      refine Or.inr ⟨⟨alt4Perm ⟨(i.1 - 12) / 4, by omega⟩, alt4Perm_mem _⟩, true,
        (((i.1 - 12) / 2) % 2 == 0), ((i.1 - 12) % 2 == 0), ?_⟩
      simp only [coe_lineVec, lineRepZ, hnot1, hnot2, ↓reduceIte]
      exact zphiVecToHalfSpace_phi3VecZ _ true _ _

private lemma zphiToReal_signZ (b : Bool) :
    zphiToReal (signZ b) = if b then 1 else -1 := by
  cases b <;> simp [signZ]

/-- Every root `v ∈ h4Roots` equals `lineVec i` or `-lineVec i` for a unique `i : Fin 60`. -/
theorem existsUnique_lineVec_of_mem_h4Roots {v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hv : v ∈ h4Roots) :
    ∃! i : Fin 60, v = lineVec i ∨ v = -lineVec i := by
  have hex : ∃ i : Fin 60, v = lineVec i ∨ v = -lineVec i := by
    rcases hv with (hv1 | hv2) | hv3
    · rcases hv1 with ⟨k, s, hk⟩
      let idx : Fin 60 := ⟨k.1, by omega⟩
      refine ⟨idx, ?_⟩
      have heq : (v : EuclideanSpace ℝ (Fin 4)) =
          if s then (lineVec idx : EuclideanSpace ℝ (Fin 4))
          else -(lineVec idx : EuclideanSpace ℝ (Fin 4)) := by
        rw [hk, coe_lineVec, lineRepZ_idx1 k]
        ext j
        by_cases hjk : j = k <;> cases s <;>
          simp [hjk, show zphiToReal 2 = 2 from map_ofNat zphiToReal 2]
      cases s
      · exact Or.inr (Subtype.ext (by simpa using heq))
      · exact Or.inl (Subtype.ext (by simpa using heq))
    · rcases hv2 with ⟨ε, hε⟩
      let a := ε 1 == ε 0
      let b := ε 2 == ε 0
      let c := ε 3 == ε 0
      let idx : Fin 60 :=
        ⟨4 + (if a then 0 else 4) + (if b then 0 else 2) + (if c then 0 else 1), by
          dsimp [a, b, c]; split_ifs <;> omega⟩
      refine ⟨idx, ?_⟩
      have hidx_eq : (v : EuclideanSpace ℝ (Fin 4)) =
          if ε 0 then (lineVec idx : EuclideanSpace ℝ (Fin 4))
          else -(lineVec idx : EuclideanSpace ℝ (Fin 4)) := by
        rw [hε, coe_lineVec, lineRepZ_idx2 a b c]
        dsimp [a, b, c]
        ext j
        fin_cases j
        · cases h0 : ε 0 <;> simp [h0, div_eq_inv_mul]
        · cases ε 0 <;> cases h1 : ε 1 <;>
            simp [h1, zphiToReal_signZ, div_eq_inv_mul]
        · cases ε 0 <;> cases h2 : ε 2 <;>
            simp [h2, zphiToReal_signZ, div_eq_inv_mul]
        · cases ε 0 <;> cases h3 : ε 3 <;>
            simp [h3, zphiToReal_signZ, div_eq_inv_mul]
      cases h0 : ε 0
      · exact Or.inr (Subtype.ext (by simpa [h0] using hidx_eq))
      · exact Or.inl (Subtype.ext (by simpa [h0] using hidx_eq))
    · rcases hv3 with ⟨⟨τ, hτ⟩, b₁, b₂, b₃, hvec⟩
      obtain ⟨t, rfl⟩ := (mem_alternatingGroup_iff_exists_alt4Perm τ).mp hτ
      let c₂ := b₁ == b₂
      let c₃ := b₁ == b₃
      let idx : Fin 60 :=
        ⟨12 + 4 * t.1 + (if c₂ then 0 else 2) + (if c₃ then 0 else 1), by
          dsimp [c₂, c₃]; split_ifs <;> omega⟩
      refine ⟨idx, ?_⟩
      have hvec' : (v : EuclideanSpace ℝ (Fin 4)) =
          if b₁ then (lineVec idx : EuclideanSpace ℝ (Fin 4))
          else -(lineVec idx : EuclideanSpace ℝ (Fin 4)) := by
        rw [hvec, coe_lineVec, lineRepZ_idx3 t c₂ c₃, zphiVecToHalfSpace_phi3VecZ]
        change LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (alt4Perm t) (h4Phi3Base b₁ b₂ b₃) = _
        cases b₁
        · simp only [Bool.false_eq_true, ↓reduceIte, c₂, c₃, Bool.false_beq, ← map_neg]
          congr 1
          ext j
          fin_cases j
          · simp [h4Phi3Base]
          · simp [h4Phi3Base]
          · cases b₂ <;> simp [h4Phi3Base]
          · cases b₃ <;> simp [h4Phi3Base]
        · simp only [↓reduceIte, c₂, c₃, Bool.true_beq]
      cases b₁
      · exact Or.inr (Subtype.ext (by simpa using hvec'))
      · exact Or.inl (Subtype.ext (by simpa using hvec'))
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  rcases hi with rfl | rfl <;> rcases hj with h | h
  · exact (lineVec_injective h).symm
  · exact absurd h (lineVec_ne_neg i j)
  · exact absurd h.symm (lineVec_ne_neg j i)
  · exact (lineVec_injective (neg_inj.mp h)).symm

/-- Bijection between `Fin 60 × Bool` and `h4Roots`. -/
noncomputable def h4RootsEquiv : Fin 60 × Bool ≃ h4Roots where
  toFun p := ⟨if p.2 then lineVec p.1 else -lineVec p.1, by
    cases p.2
    · exact neg_mem_h4Roots (lineVec_mem_h4Roots p.1)
    · exact lineVec_mem_h4Roots p.1⟩
  invFun v := by
    classical
    let i := (existsUnique_lineVec_of_mem_h4Roots v.2).choose
    exact (i, decide (v.1 = lineVec i))
  left_inv p := by
    classical
    rcases p with ⟨i, b⟩
    have hun := existsUnique_lineVec_of_mem_h4Roots (v := if b then lineVec i else -lineVec i)
      (by cases b <;> [exact neg_mem_h4Roots (lineVec_mem_h4Roots i); exact lineVec_mem_h4Roots i])
    have hi : hun.choose = i := (hun.choose_spec.2 i (by cases b <;> simp)).symm
    cases b
    · refine Prod.ext hi ?_
      change decide (-lineVec i = lineVec hun.choose) = false
      rw [hi]
      exact decide_eq_false (fun h ↦ lineVec_ne_neg i i h.symm)
    · refine Prod.ext hi ?_
      change decide (lineVec i = lineVec hun.choose) = true
      rw [hi]
      exact decide_eq_true rfl
  right_inv v := by
    classical
    apply Subtype.ext
    have hun := existsUnique_lineVec_of_mem_h4Roots v.2
    set i := hun.choose
    rcases hun.choose_spec.1 with hv | hv
    · have hdec : decide (v.1 = lineVec i) = true := decide_eq_true hv
      change (if decide (v.1 = lineVec i) then lineVec i else -lineVec i) = v.1
      rw [hdec]
      exact hv.symm
    · have hdec : decide (v.1 = lineVec i) = false :=
        decide_eq_false fun h ↦ lineVec_ne_neg i i (h.symm.trans hv)
      change (if decide (v.1 = lineVec i) then lineVec i else -lineVec i) = v.1
      rw [hdec]
      exact hv.symm

/-- Exact cardinality of `h4Roots`: $|\Phi| = 120$. -/
@[simp]
theorem ncard_h4Roots : h4Roots.ncard = 120 := by
  have hfin : Fintype h4Roots := Fintype.ofEquiv (Fin 60 × Bool) h4RootsEquiv
  rw [← Nat.card_coe_set_eq, Nat.card_congr h4RootsEquiv.symm, Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The antipodal line `{lineVec i, -lineVec i}` indexed by `i : Fin 60`. -/
noncomputable def h4Line (i : Fin 60) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {lineVec i, -lineVec i}

/-- Definitional unfolding of `h4Line`. -/
theorem h4Line_def (i : Fin 60) : h4Line i = {lineVec i, -lineVec i} := by
  rfl

/-- `h4Line i` has cardinality `2`. -/
@[simp]
theorem ncard_h4Line (i : Fin 60) : (h4Line i).ncard = 2 := by
  rw [h4Line_def]
  exact Set.ncard_pair (lineVec_ne_neg i i)

/-- The `60`-element family $\mathcal{L} = \{\{\boldsymbol{x}, -\boldsymbol{x}\} : \boldsymbol{x}
\in \Phi\}$ of antipodal lines in `h4Roots`. -/
def h4Lines : Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  { L | ∃ x ∈ h4Roots, L = {x, -x} }

/-- Equivalence identifying `Fin 60` with `h4Lines`. -/
noncomputable def h4LineEquiv : Fin 60 ≃ h4Lines where
  toFun i := ⟨h4Line i, ⟨lineVec i, lineVec_mem_h4Roots i, rfl⟩⟩
  invFun L := by
    classical
    exact (existsUnique_lineVec_of_mem_h4Roots L.2.choose_spec.1).choose
  left_inv i := by
    classical
    have hL : h4Line i ∈ h4Lines := ⟨lineVec i, lineVec_mem_h4Roots i, rfl⟩
    let x := hL.choose
    have hx : x ∈ h4Roots ∧ h4Line i = {x, -x} := hL.choose_spec
    have hun := existsUnique_lineVec_of_mem_h4Roots hx.1
    have hx_mem : x ∈ h4Line i := by rw [hx.2]; exact mem_insert x _
    have hx_eq : x = lineVec i ∨ x = -lineVec i := by simpa [h4Line_def] using hx_mem
    exact (hun.choose_spec.2 i hx_eq).symm
  right_inv L := by
    classical
    apply Subtype.ext
    rcases L with ⟨L, hL⟩
    let x := hL.choose
    have hx : x ∈ h4Roots ∧ L = {x, -x} := hL.choose_spec
    have hun := existsUnique_lineVec_of_mem_h4Roots hx.1
    set i := hun.choose
    change h4Line i = L
    rcases hun.choose_spec.1 with hxi | hxi
    · rw [hx.2, h4Line_def, hxi]
    · rw [hx.2, h4Line_def, hxi, neg_neg, Set.pair_comm]

/-- Coercion of `h4LineEquiv i` to a subset of `sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`. -/
@[simp]
theorem coe_h4LineEquiv (i : Fin 60) :
    (h4LineEquiv i : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = h4Line i := by
  unfold h4LineEquiv
  rfl

/-- Canonical `Fintype` instance on `h4Lines` transferred along `h4LineEquiv`. -/
noncomputable instance instFintypeH4Lines : Fintype h4Lines :=
  Fintype.ofEquiv (Fin 60) h4LineEquiv

/-- Canonical `DecidableEq` instance on `h4Lines` transferred along `h4LineEquiv`. -/
noncomputable instance instDecidableEqH4Lines : DecidableEq h4Lines :=
  h4LineEquiv.symm.injective.decidableEq

/-- Exact cardinality of `h4Lines`: $|\mathcal{L}| = 60$. -/
@[simp]
theorem ncard_h4Lines : h4Lines.ncard = 60 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr h4LineEquiv.symm, Nat.card_fin]

/-- Disjointness of distinct antipodal lines. -/
theorem disjoint_h4Line {i j : Fin 60} (hij : i ≠ j) : Disjoint (h4Line i) (h4Line j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  simp only [h4Line_def, mem_insert_iff, mem_singleton_iff] at hxi hxj
  rcases hxi with rfl | rfl <;> rcases hxj with h | h
  · exact hij (lineVec_injective h)
  · exact lineVec_ne_neg i j h
  · exact lineVec_ne_neg j i h.symm
  · exact hij (lineVec_injective (neg_inj.mp h))

/-- Partition of `h4Roots` into the `60` lines `h4Line i`. -/
theorem h4Roots_eq_biUnion_h4Line :
    h4Roots = ⋃ i : Fin 60, h4Line i := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, hi, -⟩ := existsUnique_lineVec_of_mem_h4Roots hv
    exact mem_iUnion.mpr ⟨i, by simpa [h4Line_def] using hi⟩
  · intro hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    rcases (by simpa [h4Line_def] using hi : v = lineVec i ∨ v = -lineVec i) with rfl | rfl
    · exact lineVec_mem_h4Roots i
    · exact neg_mem_h4Roots (lineVec_mem_h4Roots i)

/-- `h4Line i` belongs to `h4Lines`. -/
@[simp]
theorem h4Line_mem_h4Lines (i : Fin 60) : h4Line i ∈ h4Lines :=
  ⟨lineVec i, lineVec_mem_h4Roots i, rfl⟩

/-- `h4Line : Fin 60 → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)` is injective. -/
theorem h4Line_injective : Function.Injective h4Line := fun i j h ↦ by
  by_contra hij
  have hmem : lineVec i ∈ h4Line j := h ▸ (by simp [h4Line_def])
  exact Set.disjoint_left.mp (disjoint_h4Line hij) (by simp [h4Line_def]) hmem

/-- Every element of `h4Line i` equals `lineVec i` or `-lineVec i`. -/
@[simp, grind =]
theorem mem_h4Line_iff {i : Fin 60} {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ h4Line i ↔ x = lineVec i ∨ x = -lineVec i := by
  simp [h4Line_def]

/-- Union of all antipodal root lines `h4Line i` for `i ∈ C`. -/
noncomputable def rootsOfLines (C : Set (Fin 60)) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⋃ i ∈ C, h4Line i

/-- Definitional unfolding of `rootsOfLines`. -/
theorem rootsOfLines_def (C : Set (Fin 60)) :
    rootsOfLines C = ⋃ i ∈ C, h4Line i := by
  rfl

/-- Membership characterization for `rootsOfLines C`. -/
@[simp, grind =]
theorem mem_rootsOfLines {C : Set (Fin 60)} {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ rootsOfLines C ↔ ∃ i ∈ C, x = lineVec i ∨ x = -lineVec i := by
  simp [rootsOfLines_def]

/-- Every root in `rootsOfLines C` lies in `h4Roots`. -/
theorem rootsOfLines_subset_h4Roots (C : Set (Fin 60)) :
    rootsOfLines C ⊆ h4Roots := by
  intro x hx
  rcases mem_rootsOfLines.mp hx with ⟨i, -, rfl | rfl⟩
  · exact lineVec_mem_h4Roots i
  · exact neg_mem_h4Roots (lineVec_mem_h4Roots i)

/-- Antipodal negation preserves and reflects `rootsOfLines C`. -/
theorem neg_mem_rootsOfLines_iff {C : Set (Fin 60)}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    -x ∈ rootsOfLines C ↔ x ∈ rootsOfLines C := by
  simp only [mem_rootsOfLines, neg_eq_iff_eq_neg, neg_neg, or_comm]

/-- `rootsOfLines C` is always finite. -/
theorem finite_rootsOfLines (C : Set (Fin 60)) : (rootsOfLines C).Finite := by
  refine C.toFinite.biUnion fun i _ ↦ ?_
  change ({lineVec i, -lineVec i} : Set _).Finite
  exact Set.toFinite _

/-- Exact cardinality of `rootsOfLines C`: `2 * C.ncard`. -/
@[simp]
theorem ncard_rootsOfLines (C : Set (Fin 60)) : (rootsOfLines C).ncard = 2 * C.ncard := by
  classical
  let F : Finset (Fin 60) := C.toFinite.toFinset
  have hF : (F : Set (Fin 60)) = C := C.toFinite.coe_toFinset
  have heq : rootsOfLines C = ⋃ i ∈ F, h4Line i := by
    ext x
    rw [← hF]
    simp [rootsOfLines_def]
  rw [heq, ← hF, Set.ncard_coe_finset]
  have hcard : (⋃ i ∈ F, h4Line i).ncard = ∑ i ∈ F, (h4Line i).ncard := by
    induction F using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have hfa : (h4Line a).Finite := (Set.finite_singleton (-lineVec a)).insert (lineVec a)
      have hfs : (⋃ x ∈ s, h4Line x).Finite :=
        s.finite_toSet.biUnion fun i _ ↦ (Set.finite_singleton (-lineVec i)).insert (lineVec i)
      rw [Finset.set_biUnion_insert, Set.ncard_union_eq _ hfa hfs, ih, Finset.sum_insert ha]
      rw [Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hj
      exact disjoint_h4Line fun h ↦ ha (h ▸ hj)
  rw [hcard]
  simp [ncard_h4Line, mul_comm]

/-- Exact cardinality of `rootsOfLines (C : Set (Fin 60))` for `C : Finset (Fin 60)`. -/
theorem ncard_rootsOfLines_finset (C : Finset (Fin 60)) :
    (rootsOfLines (C : Set (Fin 60))).ncard = 2 * C.card := by
  rw [ncard_rootsOfLines, Set.ncard_coe_finset]

end LineEnumeration

end Papers.arxiv_2607_05099
