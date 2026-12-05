module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20473.KorepanovPentagon
public import Papers.arxiv_2606_20473.RationalRepresentation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex-Orthogonal Matrix Representation of $\overset{abc}{\mathcal{G}}^4_{n+3}$

Formalization of Section 2.3 (`main-en.tex` L375--483, Equations `eq:pentagon_korep`,
`eq:operator-1`--`eq:operator-3`, `eq:ik_jl_matrix`, `eq:jl_ik_matrix`, Remark `rem:alg_2`,
Equation `eq:wh`, and Theorem 2.3) of `main-en.tex`
(`arXiv:2606.20473`):

1. **Korepanov complex-orthogonal flip operators and matrices** (`orthogFromMinVerts`,
   `orthogQuadOp`, `orthogSingleFlipOp`, `orthogFlipMatrix`, `orthogFlipGL`).
2. **Complex orthogonality and transpose inversion** (`orthogFlipMatrix_transpose`,
   `orthogFlipMatrix_transpose_mul_self`, `orthogFlipMatrix_mul_transpose_self`,
   `orthogFlipMatrix_inv_eq_transpose`, `eq:jl_ik_matrix`).
3. **Theorem 2.3 (`orthogRepFunctor`)**: groupoid functor
   $f'_{n+3} : \overset{abc}{\mathcal{G}}^4_{n+3} \to \mathrm{GL}_{2n+1}(\mathbb{C})$ for any
   injective real parameters $\zeta : \mathrm{Fin}(n+3) \to \mathbb{R}$, together with the
   reversed matrix product formula (`eq:wh`, `orthogRepFunctor_ofWord_val`).

## Source correspondence

- `main-en.tex` Section 2.3 (`L375--483`).

## Formalization Notes

1. In `main-en.tex:411`, vertex parameters are introduced as $\zeta_i \in \mathbb{C}$, while
   Remark `rem:alg_2` (`L460`) orders vertices by strict real inequalities $\zeta_u < \zeta_s <
   \zeta_v < \zeta_t$ and `L435` takes positive square roots; `orthogRepFunctor` uses injective
   real parameters $\zeta : \mathrm{Fin}(n+3) \to \mathbb{R}$ with matrix entries in $\mathbb{C}$.
2. In `main-en.tex:465,468`, the word product formula $f'_{n+3}(g_1 \cdots g_m) = A_m \cdots A_1$
   reverses left-to-right matrix multiplication `*` (`orthogWordMatrixProduct`), matching covariant
   composition in `CategoryTheory.SingleObj (Matrix.GeneralLinearGroup (Fin (2 * n + 1)) ℂ)`.
-/

public section

namespace Papers.arxiv_2606_20473

open CategoryTheory EuclideanGeometry Matrix

/-! ### 1. Korepanov Ambient Flip Operators (Equations 2.10--2.14, Remark 2.4) -/

/-- Ambient `ℂ`-linear Korepanov flip operator for a counterclockwise quadrilateral `(i, v₁, k, v₃)`
whose minimum-parameter vertex is `i` (`isForward = true` for `ik → jl`, `false` for `jl → ik`). -/
@[expose] noncomputable def orthogFromMinVerts {m : ℕ} (ζ : Fin m → ℝ) (i v₁ k v₃ : Fin m)
    (hiv₁ : i ≠ v₁) (hv₁k : v₁ ≠ k) (hki : k ≠ i)
    (hkv₃ : k ≠ v₃) (hv₃i : v₃ ≠ i) (hv₁v₃ : v₁ ≠ v₃)
    (isForward : Bool) :
    (OrientedTriangle (Fin m) → ℂ) →ₗ[ℂ] (OrientedTriangle (Fin m) → ℂ) :=
  let j := if ζ v₁ < ζ v₃ then v₁ else v₃
  let l := if ζ v₁ < ζ v₃ then v₃ else v₁
  let isIJKL := if ζ v₁ < ζ v₃ then true else false
  let q := quadTypeOf isIJKL (ζ j) (ζ k) (ζ l)
  let c := kCos q (ζ i) (ζ j) (ζ k) (ζ l)
  let s := kSin q (ζ i) (ζ j) (ζ k) (ζ l)
  let ta := OrientedTriangle.mk i v₁ k hiv₁ hv₁k hki
  let tb := OrientedTriangle.mk i k v₃ hki.symm hkv₃ hv₃i
  let ta' := OrientedTriangle.mk i v₁ v₃ hiv₁ hv₁v₃ hv₃i
  let tb' := OrientedTriangle.mk v₁ k v₃ hv₁k hkv₃ hv₁v₃.symm
  let t_ijk := if ζ v₁ < ζ v₃ then ta else tb
  let t_ikl := if ζ v₁ < ζ v₃ then tb else ta
  { toFun := fun f t ↦
      if isForward then
        if t = ta' then c * f t_ijk + s * f t_ikl
        else if t = tb' then -s * f t_ijk + c * f t_ikl
        else if t = ta ∨ t = tb then 0
        else f t
      else
        if t = t_ijk then c * f ta' - s * f tb'
        else if t = t_ikl then s * f ta' + c * f tb'
        else if t = ta' ∨ t = tb' then 0
        else f t
    map_add' := fun f g ↦ by
      ext t; simp only [Pi.add_apply]; split_ifs <;> ring
    map_smul' := fun α f ↦ by
      ext t
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      split_ifs <;> ring }

theorem orthogFromMinVerts_apply {m : ℕ} (ζ : Fin m → ℝ) (i v₁ k v₃ : Fin m)
    (hiv₁ : i ≠ v₁) (hv₁k : v₁ ≠ k) (hki : k ≠ i)
    (hkv₃ : k ≠ v₃) (hv₃i : v₃ ≠ i) (hv₁v₃ : v₁ ≠ v₃)
    (isForward : Bool) (f : OrientedTriangle (Fin m) → ℂ) (t : OrientedTriangle (Fin m)) :
    orthogFromMinVerts ζ i v₁ k v₃ hiv₁ hv₁k hki hkv₃ hv₃i hv₁v₃ isForward f t =
      let j := if ζ v₁ < ζ v₃ then v₁ else v₃
      let l := if ζ v₁ < ζ v₃ then v₃ else v₁
      let isIJKL := if ζ v₁ < ζ v₃ then true else false
      let q := quadTypeOf isIJKL (ζ j) (ζ k) (ζ l)
      let c := kCos q (ζ i) (ζ j) (ζ k) (ζ l)
      let s := kSin q (ζ i) (ζ j) (ζ k) (ζ l)
      let ta := OrientedTriangle.mk i v₁ k hiv₁ hv₁k hki
      let tb := OrientedTriangle.mk i k v₃ hki.symm hkv₃ hv₃i
      let ta' := OrientedTriangle.mk i v₁ v₃ hiv₁ hv₁v₃ hv₃i
      let tb' := OrientedTriangle.mk v₁ k v₃ hv₁k hkv₃ hv₁v₃.symm
      let t_ijk := if ζ v₁ < ζ v₃ then ta else tb
      let t_ikl := if ζ v₁ < ζ v₃ then tb else ta
      if isForward then
        if t = ta' then c * f t_ijk + s * f t_ikl
        else if t = tb' then -s * f t_ijk + c * f t_ikl
        else if t = ta ∨ t = tb then 0
        else f t
      else
        if t = t_ijk then c * f ta' - s * f tb'
        else if t = t_ikl then s * f ta' + c * f tb'
        else if t = ta' ∨ t = tb' then 0
        else f t := rfl

/-- Ambient `ℂ`-linear Korepanov flip operator on any counterclockwise quadrilateral `(u, v, w, z)`
(`main-en.tex` Remark 2.4, `rem:alg_2`), selecting the minimum-parameter vertex as `i`. -/
@[expose] noncomputable def orthogQuadOp {m : ℕ} (ζ : Fin m → ℝ) (u v w z : Fin m)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z) :
    (OrientedTriangle (Fin m) → ℂ) →ₗ[ℂ] (OrientedTriangle (Fin m) → ℂ) :=
  if ζ u ≤ ζ v ∧ ζ u ≤ ζ w ∧ ζ u ≤ ζ z then
    orthogFromMinVerts ζ u v w z huv hvw hwu hwz hzu hvz true
  else if ζ v ≤ ζ w ∧ ζ v ≤ ζ z then
    orthogFromMinVerts ζ v w z u hvw hwz hvz.symm hzu huv hwu false
  else if ζ w ≤ ζ z then
    orthogFromMinVerts ζ w z u v hwz hzu hwu.symm huv hvw hvz.symm true
  else
    orthogFromMinVerts ζ z u v w hzu huv hvz hvw hwz hwu.symm false

theorem orthogQuadOp_def {m : ℕ} (ζ : Fin m → ℝ) (u v w z : Fin m)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z) :
    orthogQuadOp ζ u v w z huv hvw hwu hwz hzu hvz =
      if ζ u ≤ ζ v ∧ ζ u ≤ ζ w ∧ ζ u ≤ ζ z then
        orthogFromMinVerts ζ u v w z huv hvw hwu hwz hzu hvz true
      else if ζ v ≤ ζ w ∧ ζ v ≤ ζ z then
        orthogFromMinVerts ζ v w z u hvw hwz hvz.symm hzu huv hwu false
      else if ζ w ≤ ζ z then
        orthogFromMinVerts ζ w z u v hwz hzu hwu.symm huv hvw hvz.symm true
      else
        orthogFromMinVerts ζ z u v w hzu huv hvz hvw hwz hwu.symm false := rfl

/-- Invariance of `orthogQuadOp` under `180°` cyclic rotation `(u, v, w, z) ↦ (w, z, u, v)`. -/
theorem orthogQuadOp_rot {m : ℕ} (ζ : Fin m → ℝ) (hζ : Function.Injective ζ)
    (u v w z : Fin m)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z) :
    orthogQuadOp ζ w z u v hwz hzu hwu.symm huv hvw hvz.symm =
      orthogQuadOp ζ u v w z huv hvw hwu hwz hzu hvz := by
  have ne_uv : ζ u ≠ ζ v := hζ.ne huv
  have ne_uw : ζ u ≠ ζ w := hζ.ne hwu.symm
  have ne_uz : ζ u ≠ ζ z := hζ.ne hzu.symm
  have ne_vw : ζ v ≠ ζ w := hζ.ne hvw
  have ne_vz : ζ v ≠ ζ z := hζ.ne hvz
  unfold orthogQuadOp
  by_cases h1 : ζ u ≤ ζ v ∧ ζ u ≤ ζ w ∧ ζ u ≤ ζ z
  · have h_rot1 : ¬(ζ w ≤ ζ z ∧ ζ w ≤ ζ u ∧ ζ w ≤ ζ v) := fun h ↦ ne_uw (le_antisymm h1.2.1 h.2.1)
    have h_rot2 : ¬(ζ z ≤ ζ u ∧ ζ z ≤ ζ v) := fun h ↦ ne_uz (le_antisymm h1.2.2 h.1)
    rw [ite_eq_right h_rot1, ite_eq_right h_rot2, ite_eq_left h1.1, ite_eq_left h1]
  · by_cases h2 : ζ v ≤ ζ w ∧ ζ v ≤ ζ z
    · have hvu : ζ v < ζ u := lt_of_not_ge fun hle ↦ h1 ⟨hle, hle.trans h2.1, hle.trans h2.2⟩
      have h_rot1 : ¬(ζ w ≤ ζ z ∧ ζ w ≤ ζ u ∧ ζ w ≤ ζ v) := fun h ↦ ne_vw (le_antisymm h2.1 h.2.2)
      have h_rot2 : ¬(ζ z ≤ ζ u ∧ ζ z ≤ ζ v) := fun h ↦ ne_vz (le_antisymm h2.2 h.2)
      have h_rot3 : ¬(ζ u ≤ ζ v) := not_le.mpr hvu
      rw [ite_eq_right h_rot1, ite_eq_right h_rot2, ite_eq_right h_rot3,
        ite_eq_right h1, ite_eq_left h2]
    · by_cases h3 : ζ w ≤ ζ z
      · have hwu' : ζ w < ζ u := lt_of_not_ge fun hle ↦ by
          by_cases h_uv : ζ u ≤ ζ v
          · exact h1 ⟨h_uv, hle, hle.trans h3⟩
          · exact h2 ⟨(lt_of_not_ge h_uv).le.trans hle,
              ((lt_of_not_ge h_uv).le.trans hle).trans h3⟩
        have hwv : ζ w < ζ v := lt_of_not_ge fun hle ↦ h2 ⟨hle, hle.trans h3⟩
        have h_rot1 : ζ w ≤ ζ z ∧ ζ w ≤ ζ u ∧ ζ w ≤ ζ v := ⟨h3, hwu'.le, hwv.le⟩
        rw [ite_eq_left h_rot1, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      · have h3' : ζ z < ζ w := lt_of_not_ge h3
        have hzv : ζ z < ζ v := lt_of_not_ge fun hle ↦ h2 ⟨hle.trans h3'.le, hle⟩
        have hzu' : ζ z < ζ u := lt_of_not_ge fun hle ↦
          h1 ⟨hle.trans hzv.le, hle.trans h3'.le, hle⟩
        have h_rot1 : ¬(ζ w ≤ ζ z ∧ ζ w ≤ ζ u ∧ ζ w ≤ ζ v) := fun h ↦ h3 h.1
        have h_rot2 : ζ z ≤ ζ u ∧ ζ z ≤ ζ v := ⟨hzu'.le, hzv.le⟩
        rw [ite_eq_right h_rot1, ite_eq_left h_rot2,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- Canonical ambient `ℂ`-linear Korepanov operator for `IsSingleFlip H₁ H₂`. -/
noncomputable def orthogSingleFlipOp {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    (OrientedTriangle (Fin (n + 3)) → ℂ) →ₗ[ℂ] (OrientedTriangle (Fin (n + 3)) → ℂ) := by
  let u := h.choose
  let v := h.choose_spec.choose
  let w := h.choose_spec.choose_spec.choose
  let z := h.choose_spec.choose_spec.choose_spec.choose
  let hp := (isFlipPair_iff _ _ _ _ _ _).mp h.choose_spec.choose_spec.choose_spec.choose_spec
  let huv := hp.choose
  let hvw := hp.choose_spec.choose
  let hwu := hp.choose_spec.choose_spec.choose
  let hwz := hp.choose_spec.choose_spec.choose_spec.choose
  let hzu := hp.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hvz := hp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  exact orthogQuadOp ζ u v w z huv hvw hwu hwz hzu hvz

theorem orthogSingleFlipOp_eq_quad {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂)
    {u v w z : Fin (n + 3)} (hp : IsFlipPair H₁.tri H₂.tri u v w z)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z) :
    orthogSingleFlipOp ζ h = orthogQuadOp ζ u v w z huv hvw hwu hwz hzu hvz := by
  obtain ⟨u₀, v₀, w₀, z₀, hp₀, h0_uv, h0_vw, h0_wu, h0_wz, h0_zu, h0_vz, hdef⟩ :
      ∃ u₀ v₀ w₀ z₀ : Fin (n + 3), ∃ _ : IsFlipPair H₁.tri H₂.tri u₀ v₀ w₀ z₀,
        ∃ (h1 : u₀ ≠ v₀) (h2 : v₀ ≠ w₀) (h3 : w₀ ≠ u₀)
          (h4 : w₀ ≠ z₀) (h5 : z₀ ≠ u₀) (h6 : v₀ ≠ z₀),
          orthogSingleFlipOp ζ h = orthogQuadOp ζ u₀ v₀ w₀ z₀ h1 h2 h3 h4 h5 h6 :=
    ⟨_, _, _, _, h.choose_spec.choose_spec.choose_spec.choose_spec, _, _, _, _, _, _, rfl⟩
  rw [hdef]
  rcases quad_eq_or_rot_of_isFlipPair hp₀ hp with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rfl
  · exact orthogQuadOp_rot ζ hζ u v w z huv hvw hwu hwz hzu hvz

/-- The four active triangles of `orthogQuadOp ζ u v w z` are always `(u,v,w),(u,w,z),(u,v,z),
(v,w,z)`, with `(u,v,w),(u,w,z)` mapped to `0` and outside triangles preserved. -/
private theorem orthogFromMinVerts_outside {m : ℕ} (ζ : Fin m → ℝ) (i v₁ k v₃ : Fin m)
    (hiv₁ : i ≠ v₁) (hv₁k : v₁ ≠ k) (hki : k ≠ i)
    (hkv₃ : k ≠ v₃) (hv₃i : v₃ ≠ i) (hv₁v₃ : v₁ ≠ v₃)
    (isFw : Bool) (f : OrientedTriangle (Fin m) → ℂ) (t : OrientedTriangle (Fin m)) :
    let ta := OrientedTriangle.mk i v₁ k hiv₁ hv₁k hki
    let tb := OrientedTriangle.mk i k v₃ hki.symm hkv₃ hv₃i
    let ta' := OrientedTriangle.mk i v₁ v₃ hiv₁ hv₁v₃ hv₃i
    let tb' := OrientedTriangle.mk v₁ k v₃ hv₁k hkv₃ hv₁v₃.symm
    (if isFw then t ≠ ta' ∧ t ≠ tb' → (t = ta ∨ t = tb →
        orthogFromMinVerts ζ i v₁ k v₃ hiv₁ hv₁k hki hkv₃ hv₃i hv₁v₃ isFw f t = 0) ∧
      (t ≠ ta ∧ t ≠ tb →
        orthogFromMinVerts ζ i v₁ k v₃ hiv₁ hv₁k hki hkv₃ hv₃i hv₁v₃ isFw f t = f t)
    else t ≠ ta ∧ t ≠ tb → (t = ta' ∨ t = tb' →
        orthogFromMinVerts ζ i v₁ k v₃ hiv₁ hv₁k hki hkv₃ hv₃i hv₁v₃ isFw f t = 0) ∧
      (t ≠ ta' ∧ t ≠ tb' →
        orthogFromMinVerts ζ i v₁ k v₃ hiv₁ hv₁k hki hkv₃ hv₃i hv₁v₃ isFw f t = f t)) := by
  intro ta tb ta' tb'
  cases isFw
  · simp only [Bool.false_eq_true, ↓reduceIte, orthogFromMinVerts, LinearMap.coe_mk, AddHom.coe_mk]
    intro hne
    dsimp only [ta, tb, ta', tb'] at hne
    by_cases hlt : ζ v₁ < ζ v₃
    · simp only [hlt, ↓reduceIte, hne.1, hne.2]
      exact ⟨fun hor ↦ ite_eq_left hor, fun hnot ↦ ite_eq_right (not_or.mpr hnot)⟩
    · simp only [hlt, ↓reduceIte, hne.1, hne.2]
      exact ⟨fun hor ↦ ite_eq_left hor, fun hnot ↦ ite_eq_right (not_or.mpr hnot)⟩
  · simp only [↓reduceIte, orthogFromMinVerts, LinearMap.coe_mk, AddHom.coe_mk]
    intro hne
    dsimp only [ta, tb, ta', tb'] at hne
    simp only [hne.1, hne.2, ↓reduceIte]
    exact ⟨fun hor ↦ ite_eq_left hor, fun hnot ↦ ite_eq_right (not_or.mpr hnot)⟩

theorem orthogQuadOp_outside_and_zero {m : ℕ} (ζ : Fin m → ℝ) (u v w z : Fin m)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z)
    (f : OrientedTriangle (Fin m) → ℂ) (t : OrientedTriangle (Fin m)) :
    let t1 := OrientedTriangle.mk u v w huv hvw hwu
    let t2 := OrientedTriangle.mk u w z hwu.symm hwz hzu
    let t1' := OrientedTriangle.mk u v z huv hvz hzu
    let t2' := OrientedTriangle.mk v w z hvw hwz hvz.symm
    (t ≠ t1' ∧ t ≠ t2' → (t = t1 ∨ t = t2) →
      orthogQuadOp ζ u v w z huv hvw hwu hwz hzu hvz f t = 0) ∧
    (t ≠ t1 ∧ t ≠ t2 ∧ t ≠ t1' ∧ t ≠ t2' →
      orthogQuadOp ζ u v w z huv hvw hwu hwz hzu hvz f t = f t) := by
  intro t1 t2 t1' t2'
  have e_vwu : OrientedTriangle.mk v w u hvw hwu huv = t1 :=
    (OrientedTriangle.mk_cyclic u v w huv hvw hwu).symm
  have e_wuv : OrientedTriangle.mk w u v hwu huv hvw = t1 :=
    OrientedTriangle.mk_cyclic w u v hwu huv hvw
  have e_wzu : OrientedTriangle.mk w z u hwz hzu hwu.symm = t2 :=
    (OrientedTriangle.mk_cyclic u w z hwu.symm hwz hzu).symm
  have e_zuw : OrientedTriangle.mk z u w hzu hwu.symm hwz = t2 :=
    OrientedTriangle.mk_cyclic z u w hzu hwu.symm hwz
  have e_vzu : OrientedTriangle.mk v z u hvz hzu huv = t1' :=
    (OrientedTriangle.mk_cyclic u v z huv hvz hzu).symm
  have e_zuv : OrientedTriangle.mk z u v hzu huv hvz = t1' :=
    OrientedTriangle.mk_cyclic z u v hzu huv hvz
  have e_wzv : OrientedTriangle.mk w z v hwz hvz.symm hvw = t2' :=
    (OrientedTriangle.mk_cyclic v w z hvw hwz hvz.symm).symm
  have e_zvw : OrientedTriangle.mk z v w hvz.symm hvw hwz = t2' :=
    OrientedTriangle.mk_cyclic z v w hvz.symm hvw hwz
  unfold orthogQuadOp
  split_ifs
  · have ho := orthogFromMinVerts_outside ζ u v w z huv hvw hwu hwz hzu hvz true f t
    dsimp only at ho
    exact ⟨fun hne hor ↦ (ho hne).1 hor, fun h4 ↦ (ho ⟨h4.2.2.1, h4.2.2.2⟩).2 ⟨h4.1, h4.2.1⟩⟩
  · have ho := orthogFromMinVerts_outside ζ v w z u hvw hwz hvz.symm hzu huv hwu false f t
    dsimp only at ho
    rw [e_vzu, e_vwu, e_wzu] at ho
    exact ⟨fun hne hor ↦ (ho ⟨hne.2, hne.1⟩).1 hor,
      fun h4 ↦ (ho ⟨h4.2.2.2, h4.2.2.1⟩).2 ⟨h4.1, h4.2.1⟩⟩
  · have ho := orthogFromMinVerts_outside ζ w z u v hwz hzu hwu.symm huv hvw hvz.symm true f t
    dsimp only at ho
    rw [e_wzu, e_wuv, e_wzv, e_zuv] at ho
    exact ⟨fun hne hor ↦ (ho ⟨hne.2, hne.1⟩).1 hor.symm,
      fun h4 ↦ (ho ⟨h4.2.2.2, h4.2.2.1⟩).2 ⟨h4.2.1, h4.1⟩⟩
  · have ho := orthogFromMinVerts_outside ζ z u v w hzu huv hvz hvw hwz hwu.symm false f t
    dsimp only at ho
    rw [e_zuv, e_zvw, e_zuw] at ho
    exact ⟨fun hne hor ↦ (ho hne).1 hor.symm,
      fun h4 ↦ (ho ⟨h4.2.2.1, h4.2.2.2⟩).2 ⟨h4.2.1, h4.1⟩⟩

theorem orthogSingleFlipOp_supp {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂)
    (f : OrientedTriangle (Fin (n + 3)) → ℂ) (hf : ∀ t ∉ H₁.tri.tris, f t = 0) :
    ∀ t ∉ H₂.tri.tris, orthogSingleFlipOp ζ h f t = 0 := by
  obtain ⟨u, v, w, z, hp⟩ := id h
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
    ⟨huv, hvw, hwu, hwz, hzu, hvz, -, _, _, ht1', ht2', hrest⟩
  rw [orthogSingleFlipOp_eq_quad ζ hζ h hp huv hvw hwu hwz hzu hvz]
  intro t ht_not2
  have hne1' : t ≠ OrientedTriangle.mk u v z huv hvz hzu := fun heq ↦ ht_not2 (heq ▸ ht1')
  have hne2' : t ≠ OrientedTriangle.mk v w z hvw hwz hvz.symm := fun heq ↦ ht_not2 (heq ▸ ht2')
  obtain ⟨hzero, hout⟩ := orthogQuadOp_outside_and_zero ζ u v w z huv hvw hwu hwz hzu hvz f t
  by_cases hor : t = OrientedTriangle.mk u v w huv hvw hwu ∨
      t = OrientedTriangle.mk u w z hwu.symm hwz hzu
  · exact hzero ⟨hne1', hne2'⟩ hor
  · rw [not_or] at hor
    rw [hout ⟨hor.1, hor.2, hne1', hne2'⟩]
    apply hf t; intro ht_in1
    have hm_er : t ∈ (H₁.tri.tris.erase _).erase _ :=
      Finset.mem_erase.mpr ⟨hor.2, Finset.mem_erase.mpr ⟨hor.1, ht_in1⟩⟩
    rw [hrest] at hm_er
    exact ht_not2 (Finset.erase_subset _ _ (Finset.erase_subset _ _ hm_er))

/-- The $(2n + 1) \times (2n + 1)$ complex-orthogonal flip matrix $A^{H_1}_{H_2}$ (`main-en.tex`
L440, Equation `eq:ik_jl_matrix` / `eq:jl_ik_matrix`). -/
@[expose] noncomputable def orthogFlipMatrix {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ :=
  matOfAmbientOp H₁ H₂ (orthogSingleFlipOp ζ h)

theorem orthogFlipMatrix_def {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    orthogFlipMatrix ζ h = matOfAmbientOp H₁ H₂ (orthogSingleFlipOp ζ h) := rfl

/-! ### 2. Complex Orthogonality, Transpose Inversion, and Groupoid Relations II--IV -/

private theorem orthogQuadOp_symm_eq_flip_dir {m : ℕ} (ζ : Fin m → ℝ) (hζ : Function.Injective ζ)
    (u v w z : Fin m)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z) :
    (ζ u ≤ ζ v ∧ ζ u ≤ ζ w ∧ ζ u ≤ ζ z →
      orthogQuadOp ζ v w z u hvw hwz hvz.symm hzu huv hwu =
        orthogFromMinVerts ζ u v w z huv hvw hwu hwz hzu hvz false) ∧
    (¬(ζ u ≤ ζ v ∧ ζ u ≤ ζ w ∧ ζ u ≤ ζ z) → (ζ v ≤ ζ w ∧ ζ v ≤ ζ z) →
      orthogQuadOp ζ v w z u hvw hwz hvz.symm hzu huv hwu =
        orthogFromMinVerts ζ v w z u hvw hwz hvz.symm hzu huv hwu true) ∧
    (¬(ζ u ≤ ζ v ∧ ζ u ≤ ζ w ∧ ζ u ≤ ζ z) → ¬(ζ v ≤ ζ w ∧ ζ v ≤ ζ z) → ζ w ≤ ζ z →
      orthogQuadOp ζ v w z u hvw hwz hvz.symm hzu huv hwu =
        orthogFromMinVerts ζ w z u v hwz hzu hwu.symm huv hvw hvz.symm false) ∧
    (¬(ζ u ≤ ζ v ∧ ζ u ≤ ζ w ∧ ζ u ≤ ζ z) → ¬(ζ v ≤ ζ w ∧ ζ v ≤ ζ z) → ¬(ζ w ≤ ζ z) →
      orthogQuadOp ζ v w z u hvw hwz hvz.symm hzu huv hwu =
        orthogFromMinVerts ζ z u v w hzu huv hvz hvw hwz hwu.symm true) := by
  have ne_uv : ζ u ≠ ζ v := hζ.ne huv
  have ne_uw : ζ u ≠ ζ w := hζ.ne hwu.symm
  have ne_uz : ζ u ≠ ζ z := hζ.ne hzu.symm
  refine ⟨fun h1 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 h3 ↦ ?_, fun h1 h2 h3 ↦ ?_⟩ <;>
    unfold orthogQuadOp
  · have c1 : ¬(ζ v ≤ ζ w ∧ ζ v ≤ ζ z ∧ ζ v ≤ ζ u) := fun h ↦ ne_uv (le_antisymm h1.1 h.2.2)
    have c2 : ¬(ζ w ≤ ζ z ∧ ζ w ≤ ζ u) := fun h ↦ ne_uw (le_antisymm h1.2.1 h.2)
    have c3 : ¬(ζ z ≤ ζ u) := fun h ↦ ne_uz (le_antisymm h1.2.2 h)
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
  · have hvu : ζ v < ζ u := lt_of_not_ge fun hle ↦ h1 ⟨hle, hle.trans h2.1, hle.trans h2.2⟩
    have c1 : ζ v ≤ ζ w ∧ ζ v ≤ ζ z ∧ ζ v ≤ ζ u := ⟨h2.1, h2.2, hvu.le⟩
    rw [ite_eq_left c1]
  · have hwu' : ζ w < ζ u := lt_of_not_ge fun hle ↦ by
      by_cases huv' : ζ u ≤ ζ v
      · exact h1 ⟨huv', hle, hle.trans h3⟩
      · exact h2 ⟨(lt_of_not_ge huv').le.trans hle,
          ((lt_of_not_ge huv').le.trans hle).trans h3⟩
    have c1 : ¬(ζ v ≤ ζ w ∧ ζ v ≤ ζ z ∧ ζ v ≤ ζ u) := fun h ↦ h2 ⟨h.1, h.2.1⟩
    have c2 : ζ w ≤ ζ z ∧ ζ w ≤ ζ u := ⟨h3, hwu'.le⟩
    rw [ite_eq_right c1, ite_eq_left c2]
  · have h3' : ζ z < ζ w := lt_of_not_ge h3
    have hzv : ζ z < ζ v := lt_of_not_ge fun hle ↦ h2 ⟨hle.trans h3'.le, hle⟩
    have hzu' : ζ z < ζ u := lt_of_not_ge fun hle ↦
      h1 ⟨hle.trans hzv.le, hle.trans h3'.le, hle⟩
    have c1 : ¬(ζ v ≤ ζ w ∧ ζ v ≤ ζ z ∧ ζ v ≤ ζ u) := fun h ↦ not_le.mpr hzv h.2.1
    have c2 : ¬(ζ w ≤ ζ z ∧ ζ w ≤ ζ u) := fun h ↦ h3 h.1
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left hzu'.le]

private theorem orthogFromMinVerts_comp_inv {m : ℕ} (ζ : Fin m → ℝ) (hζ : Function.Injective ζ)
    (i v₁ k v₃ : Fin m)
    (hiv₁ : i ≠ v₁) (hv₁k : v₁ ≠ k) (hki : k ≠ i)
    (hkv₃ : k ≠ v₃) (hv₃i : v₃ ≠ i) (hv₁v₃ : v₁ ≠ v₃)
    (isFw : Bool) (f : OrientedTriangle (Fin m) → ℂ) (t : OrientedTriangle (Fin m))
    (ht_disj : if isFw then
      t ≠ OrientedTriangle.mk i v₁ v₃ hiv₁ hv₁v₃ hv₃i ∧
        t ≠ OrientedTriangle.mk v₁ k v₃ hv₁k hkv₃ hv₁v₃.symm
    else
      t ≠ OrientedTriangle.mk i v₁ k hiv₁ hv₁k hki ∧
        t ≠ OrientedTriangle.mk i k v₃ hki.symm hkv₃ hv₃i) :
    orthogFromMinVerts ζ i v₁ k v₃ hiv₁ hv₁k hki hkv₃ hv₃i hv₁v₃ (!isFw)
      (orthogFromMinVerts ζ i v₁ k v₃ hiv₁ hv₁k hki hkv₃ hv₃i hv₁v₃ isFw f) t = f t := by
  obtain ⟨hne_ab, hne_aa', hne_ab', hne_ba', hne_bb', hne_a'b'⟩ :=
    quad_four_tris_distinct i v₁ k v₃ hiv₁ hv₁k hki hkv₃ hv₃i hv₁v₃
  let j := if ζ v₁ < ζ v₃ then v₁ else v₃
  let l := if ζ v₁ < ζ v₃ then v₃ else v₁
  let isIJKL := if ζ v₁ < ζ v₃ then true else false
  have hjl_ne : ζ j ≠ ζ l := by
    dsimp only [j, l]; split_ifs <;> [exact hζ.ne hv₁v₃; exact hζ.ne hv₁v₃.symm]
  have hpyth : kCos (quadTypeOf isIJKL (ζ j) (ζ k) (ζ l)) (ζ i) (ζ j) (ζ k) (ζ l) ^ 2 +
      kSin (quadTypeOf isIJKL (ζ j) (ζ k) (ζ l)) (ζ i) (ζ j) (ζ k) (ζ l) ^ 2 = 1 :=
    kCos_sq_add_kSin_sq _ (hζ.ne hki.symm) hjl_ne
  dsimp only [orthogFromMinVerts, LinearMap.coe_mk, AddHom.coe_mk, j, l, isIJKL] at hpyth ⊢
  set ta := OrientedTriangle.mk i v₁ k hiv₁ hv₁k hki
  set tb := OrientedTriangle.mk i k v₃ hki.symm hkv₃ hv₃i
  set ta' := OrientedTriangle.mk i v₁ v₃ hiv₁ hv₁v₃ hv₃i
  set tb' := OrientedTriangle.mk v₁ k v₃ hv₁k hkv₃ hv₁v₃.symm
  cases isFw <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    at ht_disj ⊢ <;>
    (by_cases hlt : ζ v₁ < ζ v₃ <;> simp only [hlt, ↓reduceIte] at hpyth ⊢) <;>
    { split_ifs <;>
        first
        | linear_combination f ta' * hpyth
        | linear_combination f tb' * hpyth
        | linear_combination f ta * hpyth
        | linear_combination f tb * hpyth
        | rfl
        | grind }

private lemma adjoint_ite_aux {α : Type*} [DecidableEq α]
    (x₁ x₂ y₁ y₂ t₁ t₂ : α) (cv sv : ℂ)
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) (ht₁ : t₁ ≠ x₁ ∧ t₁ ≠ x₂) (ht₂ : t₂ ≠ y₁ ∧ t₂ ≠ y₂) :
    (if t₂ = x₁ then cv * (if y₁ = t₁ then 1 else 0) - sv * (if y₂ = t₁ then 1 else 0)
     else if t₂ = x₂ then sv * (if y₁ = t₁ then 1 else 0) + cv * (if y₂ = t₁ then 1 else 0)
     else if t₂ = y₁ ∨ t₂ = y₂ then 0
     else if t₂ = t₁ then 1 else 0) =
    (if t₁ = y₁ then cv * (if x₁ = t₂ then 1 else 0) + sv * (if x₂ = t₂ then 1 else 0)
     else if t₁ = y₂ then -sv * (if x₁ = t₂ then 1 else 0) + cv * (if x₂ = t₂ then 1 else 0)
     else if t₁ = x₁ ∨ t₁ = x₂ then 0
     else if t₁ = t₂ then 1 else 0) := by
  rcases eq_or_ne t₂ x₁ with rfl | h2x1
  · rcases eq_or_ne t₁ y₁ with rfl | h1y1
    · simp [hy.symm, hx.symm]
    · rcases eq_or_ne t₁ y₂ with rfl | h1y2
      · simp [h1y1, hy, hx.symm]
      · simp [h1y1, h1y2, Ne.symm h1y1, Ne.symm h1y2, ht₁.1, ht₁.2]
  · rcases eq_or_ne t₂ x₂ with rfl | h2x2
    · rcases eq_or_ne t₁ y₁ with rfl | h1y1
      · simp [h2x1, hy.symm, hx]
      · rcases eq_or_ne t₁ y₂ with rfl | h1y2
        · simp [h2x1, h1y1, hy, hx]
        · simp [h2x1, h1y1, h1y2, Ne.symm h1y1, Ne.symm h1y2, ht₁.1, ht₁.2]
    · rcases eq_or_ne t₁ y₁ with rfl | h1y1
      · simp [h2x1, h2x2, Ne.symm h2x1, Ne.symm h2x2, ht₂.1, ht₂.2]
      · rcases eq_or_ne t₁ y₂ with rfl | h1y2
        · simp [h2x1, h2x2, Ne.symm h2x1, Ne.symm h2x2, h1y1, ht₂.1, ht₂.2]
        · rcases eq_or_ne t₁ t₂ with rfl | h12
          · simp [h2x1, h2x2, h1y1, h1y2]
          · simp [h2x1, h2x2, h1y1, h1y2, h12, h12.symm, ht₁.1, ht₁.2, ht₂.1, ht₂.2]

private lemma adjoint_ite_aux2 {α : Type*} [DecidableEq α]
    (x₁ x₂ y₁ y₂ t₁ t₂ : α) (cv sv : ℂ)
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) (ht₁ : t₁ ≠ x₁ ∧ t₁ ≠ x₂) (ht₂ : t₂ ≠ y₁ ∧ t₂ ≠ y₂) :
    (if t₂ = x₁ then cv * (if y₁ = t₁ then 1 else 0) - sv * (if y₂ = t₁ then 1 else 0)
     else if t₂ = x₂ then sv * (if y₁ = t₁ then 1 else 0) + cv * (if y₂ = t₁ then 1 else 0)
     else if t₂ = y₁ ∨ t₂ = y₂ then 0
     else if t₂ = t₁ then 1 else 0) =
    (if t₁ = y₁ then cv * (if x₁ = t₂ then 1 else 0) + sv * (if x₂ = t₂ then 1 else 0)
     else if t₁ = y₂ then -sv * (if x₁ = t₂ then 1 else 0) + cv * (if x₂ = t₂ then 1 else 0)
     else if t₁ = x₂ ∨ t₁ = x₁ then 0
     else if t₁ = t₂ then 1 else 0) := by
  rw [ite_eq_right (not_or.mpr ⟨ht₁.2, ht₁.1⟩)]
  have h := adjoint_ite_aux x₁ x₂ y₁ y₂ t₁ t₂ cv sv hx hy ht₁ ht₂
  rwa [ite_eq_right (not_or.mpr ht₁)] at h

private theorem orthogFromMinVerts_adjoint {m : ℕ} (ζ : Fin m → ℝ) (i v₁ k v₃ : Fin m)
    (hiv₁ : i ≠ v₁) (hv₁k : v₁ ≠ k) (hki : k ≠ i)
    (hkv₃ : k ≠ v₃) (hv₃i : v₃ ≠ i) (hv₁v₃ : v₁ ≠ v₃)
    (isFw : Bool) (t₁ t₂ : OrientedTriangle (Fin m))
    (ht₁ : if isFw then
      t₁ ≠ OrientedTriangle.mk i v₁ v₃ hiv₁ hv₁v₃ hv₃i ∧
        t₁ ≠ OrientedTriangle.mk v₁ k v₃ hv₁k hkv₃ hv₁v₃.symm
    else
      t₁ ≠ OrientedTriangle.mk i v₁ k hiv₁ hv₁k hki ∧
        t₁ ≠ OrientedTriangle.mk i k v₃ hki.symm hkv₃ hv₃i)
    (ht₂ : if isFw then
      t₂ ≠ OrientedTriangle.mk i v₁ k hiv₁ hv₁k hki ∧
        t₂ ≠ OrientedTriangle.mk i k v₃ hki.symm hkv₃ hv₃i
    else
      t₂ ≠ OrientedTriangle.mk i v₁ v₃ hiv₁ hv₁v₃ hv₃i ∧
        t₂ ≠ OrientedTriangle.mk v₁ k v₃ hv₁k hkv₃ hv₁v₃.symm) :
    orthogFromMinVerts ζ i v₁ k v₃ hiv₁ hv₁k hki hkv₃ hv₃i hv₁v₃ isFw
      (triBasisInd ℂ t₁) t₂ =
    orthogFromMinVerts ζ i v₁ k v₃ hiv₁ hv₁k hki hkv₃ hv₃i hv₁v₃ (!isFw)
      (triBasisInd ℂ t₂) t₁ := by
  obtain ⟨hne_ab, _, _, _, _, hne_a'b'⟩ :=
    quad_four_tris_distinct i v₁ k v₃ hiv₁ hv₁k hki hkv₃ hv₃i hv₁v₃
  dsimp only [orthogFromMinVerts, LinearMap.coe_mk, AddHom.coe_mk, triBasisInd_def]
  cases isFw <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    at ht₁ ht₂ ⊢ <;>
    (by_cases hlt : ζ v₁ < ζ v₃ <;> simp only [hlt, ↓reduceIte])
  · exact adjoint_ite_aux _ _ _ _ t₁ t₂ _ _ hne_ab hne_a'b' ht₁ ht₂
  · exact adjoint_ite_aux2 _ _ _ _ t₁ t₂ _ _ hne_ab.symm hne_a'b' ⟨ht₁.2, ht₁.1⟩ ht₂
  · exact (adjoint_ite_aux _ _ _ _ t₂ t₁ _ _ hne_ab hne_a'b' ht₂ ht₁).symm
  · exact (adjoint_ite_aux2 _ _ _ _ t₂ t₁ _ _ hne_ab.symm hne_a'b' ⟨ht₂.2, ht₂.1⟩ ht₁).symm

/-- Transpose symmetry $A_{jlik} = A_{ikjl}^{\mathsf{T}}$ (`main-en.tex` L456). -/
theorem orthogFlipMatrix_transpose {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    (orthogFlipMatrix ζ h)ᵀ = orthogFlipMatrix ζ h.symm := by
  ext r c
  rw [Matrix.transpose_apply]
  unfold orthogFlipMatrix
  change orthogSingleFlipOp ζ h (triBasisInd ℂ (triBasisEquiv H₁ r).1) (triBasisEquiv H₂ c).1 =
    orthogSingleFlipOp ζ h.symm (triBasisInd ℂ (triBasisEquiv H₂ c).1) (triBasisEquiv H₁ r).1
  obtain ⟨u, v, w, z, hp⟩ := id h
  have hp_sym := hp.symm
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
    ⟨huv, hvw, hwu, hwz, hzu, hvz, -, _, _, _, _, -⟩
  have hvz_not1 : s(v, z) ∉ H₁.tri.edges := isFlipPair_notMem_edges_and_tris hp
  have huw_not2 : s(w, u) ∉ H₂.tri.edges := isFlipPair_notMem_edges_and_tris hp_sym
  rw [orthogSingleFlipOp_eq_quad ζ hζ h hp huv hvw hwu hwz hzu hvz,
    orthogSingleFlipOp_eq_quad ζ hζ h.symm hp_sym hvw hwz hvz.symm hzu huv hwu]
  let t₁ := (triBasisEquiv H₁ r).1
  let t₂ := (triBasisEquiv H₂ c).1
  have ht₁_in : t₁ ∈ H₁.tri.tris := (triBasisEquiv H₁ r).2
  have ht₂_in : t₂ ∈ H₂.tri.tris := (triBasisEquiv H₂ c).2
  have ht1_not_vz : ∀ x : OrientedTriangle (Fin (n + 3)),
      s(v, z) ∈ x.edges → t₁ ≠ x := fun x hx heq ↦
    hvz_not1 (H₁.tri.tri_edges_subset _ (heq ▸ ht₁_in) hx)
  have ht2_not_uw : ∀ x : OrientedTriangle (Fin (n + 3)),
      s(w, u) ∈ x.edges → t₂ ≠ x := fun x hx heq ↦
    huw_not2 (H₂.tri.tri_edges_subset _ (heq ▸ ht₂_in) hx)
  obtain ⟨s1, s2, s3, s4⟩ :=
    orthogQuadOp_symm_eq_flip_dir ζ hζ u v w z huv hvw hwu hwz hzu hvz
  by_cases c1 : ζ u ≤ ζ v ∧ ζ u ≤ ζ w ∧ ζ u ≤ ζ z
  · rw [s1 c1]; unfold orthogQuadOp; rw [ite_eq_left c1]
    exact orthogFromMinVerts_adjoint ζ u v w z huv hvw hwu hwz hzu hvz true t₁ t₂
      ⟨ht1_not_vz _ (by simp), ht1_not_vz _ (by simp)⟩
      ⟨ht2_not_uw _ (by simp), ht2_not_uw _ (by simp)⟩
  · by_cases c2 : ζ v ≤ ζ w ∧ ζ v ≤ ζ z
    · rw [s2 c1 c2]; unfold orthogQuadOp; rw [ite_eq_right c1, ite_eq_left c2]
      exact orthogFromMinVerts_adjoint ζ v w z u hvw hwz hvz.symm hzu huv hwu false t₁ t₂
        ⟨ht1_not_vz _ (by simp), ht1_not_vz _ (by simp)⟩
        ⟨ht2_not_uw _ (by simp), ht2_not_uw _ (by simp)⟩
    · by_cases c3 : ζ w ≤ ζ z
      · rw [s3 c1 c2 c3]; unfold orthogQuadOp
        rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
        exact orthogFromMinVerts_adjoint ζ w z u v hwz hzu hwu.symm huv hvw hvz.symm true t₁ t₂
          ⟨ht1_not_vz _ (by simp), ht1_not_vz _ (by simp)⟩
          ⟨ht2_not_uw _ (by simp), ht2_not_uw _ (by simp)⟩
      · rw [s4 c1 c2 c3]; unfold orthogQuadOp
        rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
        exact orthogFromMinVerts_adjoint ζ z u v w hzu huv hvz hvw hwz hwu.symm false t₁ t₂
          ⟨ht1_not_vz _ (by simp), ht1_not_vz _ (by simp)⟩
          ⟨ht2_not_uw _ (by simp), ht2_not_uw _ (by simp)⟩

/-- Relation II (`rel:4_cycle`) and inverse formula $A_{jlik} A_{ikjl} = I_{2n+1}$. -/
theorem orthogFlipMatrix_mul_symm {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    orthogFlipMatrix ζ h.symm * orthogFlipMatrix ζ h = 1 := by
  rw [orthogFlipMatrix, orthogFlipMatrix,
    matOfAmbientOp_comp H₁ H₂ H₁ _ _ (orthogSingleFlipOp_supp ζ hζ h)]
  apply matOfAmbientOp_id_of_eq_on H₁
  intro f _ t ht_in1
  obtain ⟨u, v, w, z, hp⟩ := id h
  have hp_sym := hp.symm
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
    ⟨huv, hvw, hwu, hwz, hzu, hvz, -, _, _, _, _, -⟩
  have hvz_not1 : s(v, z) ∉ H₁.tri.edges := isFlipPair_notMem_edges_and_tris hp
  have ht_not_vz : ∀ x : OrientedTriangle (Fin (n + 3)),
      s(v, z) ∈ x.edges → t ≠ x := fun x hx heq ↦
    hvz_not1 (H₁.tri.tri_edges_subset _ (heq ▸ ht_in1) hx)
  rw [LinearMap.comp_apply,
    orthogSingleFlipOp_eq_quad ζ hζ h hp huv hvw hwu hwz hzu hvz,
    orthogSingleFlipOp_eq_quad ζ hζ h.symm hp_sym hvw hwz hvz.symm hzu huv hwu]
  obtain ⟨s1, s2, s3, s4⟩ :=
    orthogQuadOp_symm_eq_flip_dir ζ hζ u v w z huv hvw hwu hwz hzu hvz
  by_cases c1 : ζ u ≤ ζ v ∧ ζ u ≤ ζ w ∧ ζ u ≤ ζ z
  · rw [s1 c1]; unfold orthogQuadOp; rw [ite_eq_left c1]
    exact orthogFromMinVerts_comp_inv ζ hζ u v w z huv hvw hwu hwz hzu hvz true f t
      ⟨ht_not_vz _ (by simp), ht_not_vz _ (by simp)⟩
  · by_cases c2 : ζ v ≤ ζ w ∧ ζ v ≤ ζ z
    · rw [s2 c1 c2]; unfold orthogQuadOp; rw [ite_eq_right c1, ite_eq_left c2]
      exact orthogFromMinVerts_comp_inv ζ hζ v w z u hvw hwz hvz.symm hzu huv hwu false f t
        ⟨ht_not_vz _ (by simp), ht_not_vz _ (by simp)⟩
    · by_cases c3 : ζ w ≤ ζ z
      · rw [s3 c1 c2 c3]; unfold orthogQuadOp
        rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
        exact orthogFromMinVerts_comp_inv ζ hζ w z u v hwz hzu hwu.symm huv hvw hvz.symm true f t
          ⟨ht_not_vz _ (by simp), ht_not_vz _ (by simp)⟩
      · rw [s4 c1 c2 c3]; unfold orthogQuadOp
        rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
        exact orthogFromMinVerts_comp_inv ζ hζ z u v w hzu huv hvz hvw hwz hwu.symm false f t
          ⟨ht_not_vz _ (by simp), ht_not_vz _ (by simp)⟩

theorem orthogFlipMatrix_symm_mul {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    orthogFlipMatrix ζ h * orthogFlipMatrix ζ h.symm = 1 := by
  have hh : h.symm.symm = h := Subsingleton.elim _ _
  simpa [hh] using orthogFlipMatrix_mul_symm ζ hζ h.symm

/-- Complex orthogonality $(A^{H_1}_{H_2})^{\mathsf{T}} A^{H_1}_{H_2} = I_{2n+1}$ (`main-en.tex`
Section 2.3 & Section 2.4). -/
theorem orthogFlipMatrix_transpose_mul_self {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    (orthogFlipMatrix ζ h)ᵀ * orthogFlipMatrix ζ h = 1 := by
  rw [orthogFlipMatrix_transpose ζ hζ h]
  exact orthogFlipMatrix_mul_symm ζ hζ h

/-- Right complex orthogonality $A^{H_1}_{H_2} (A^{H_1}_{H_2})^{\mathsf{T}} = I_{2n+1}$. -/
theorem orthogFlipMatrix_mul_transpose_self {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    orthogFlipMatrix ζ h * (orthogFlipMatrix ζ h)ᵀ = 1 := by
  rw [orthogFlipMatrix_transpose ζ hζ h]
  exact orthogFlipMatrix_symm_mul ζ hζ h

/-- Invertible unit $A^{H_1}_{H_2} \in \mathrm{GL}_{2n+1}(\mathbb{C})$ of a single flip. -/
noncomputable def orthogFlipGL {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    Matrix.GeneralLinearGroup (Fin (2 * n + 1)) ℂ where
  val := orthogFlipMatrix ζ h
  inv := orthogFlipMatrix ζ h.symm
  val_inv := orthogFlipMatrix_symm_mul ζ hζ h
  inv_val := orthogFlipMatrix_mul_symm ζ hζ h

/-- Equation (`eq:jl_ik_matrix`, `main-en.tex` L456): $A_{jlik} = A_{ikjl}^{-1}$. -/
theorem orthogFlipGL_symm_eq_inv {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    orthogFlipGL ζ hζ h.symm = (orthogFlipGL ζ hζ h)⁻¹ :=
  Units.ext rfl

/-! ### 3. Pentagon Relation via `KorepanovPentagon.pentagon_product_eq_one` -/

private def pentBasis5 (s : Fin 5) (k : Fin 3) : OrientedTriangle (Fin 5) :=
  OrientedTriangle.mk (pentagonTriang s k).1 (pentagonTriang s k).2.1 (pentagonTriang s k).2.2
    (by fin_cases s <;> fin_cases k <;> decide)
    (by fin_cases s <;> fin_cases k <;> decide)
    (by fin_cases s <;> fin_cases k <;> decide)

private theorem pentBasis5_injective (s : Fin 5) : Function.Injective (pentBasis5 s) := by
  intro a b h
  fin_cases s <;> fin_cases a <;> fin_cases b <;>
    first | rfl | exact absurd h (by simp [pentBasis5, pentagonTriang_apply])

private def triCycEq5 (t₁ t₂ : Fin 5 × Fin 5 × Fin 5) : Bool :=
  let (a, b, c) := t₁
  let (x, y, z) := t₂
  (a == x && b == y && c == z) || (a == y && b == z && c == x) || (a == z && b == x && c == y)

private lemma mk_eq_iff_triCycEq5 {a b c x y z : Fin 5}
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) (h4 : x ≠ y) (h5 : y ≠ z) (h6 : z ≠ x) :
    OrientedTriangle.mk a b c h1 h2 h3 = OrientedTriangle.mk x y z h4 h5 h6 ↔
      triCycEq5 (a, b, c) (x, y, z) = true := by
  simp only [orientedTriangle_mk_eq_mk_iff, triCycEq5, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq]
  tauto

private def lhsCoeff5 (s : Fin 5) (i v₁ k v₃ : Fin 5) (isFw blt : Bool) (r col : Fin 3) :
    ℤ × ℤ × ℤ :=
  let ta := (i, v₁, k); let tb := (i, k, v₃)
  let ta' := (i, v₁, v₃); let tb' := (v₁, k, v₃)
  let t_ijk := if blt then ta else tb
  let t_ikl := if blt then tb else ta
  let t_src := pentagonTriang s col
  let t_dst := pentagonTriang (s + 1) r
  let f (u : Fin 5 × Fin 5 × Fin 5) : ℤ := if triCycEq5 u t_src then 1 else 0
  if isFw then
    if triCycEq5 t_dst ta' then (f t_ijk, f t_ikl, 0)
    else if triCycEq5 t_dst tb' then (f t_ikl, -f t_ijk, 0)
    else if triCycEq5 t_dst ta || triCycEq5 t_dst tb then (0, 0, 0)
    else (0, 0, f t_dst)
  else
    if triCycEq5 t_dst t_ijk then (f ta', -f tb', 0)
    else if triCycEq5 t_dst t_ikl then (f tb', f ta', 0)
    else if triCycEq5 t_dst ta' || triCycEq5 t_dst tb' then (0, 0, 0)
    else (0, 0, f t_dst)

private def rhsCoeff5 (s : Fin 5) (i v₁ k v₃ : Fin 5) (isFw blt : Bool) (r col : Fin 3) :
    ℤ × ℤ × ℤ :=
  let j := if blt then v₁ else v₃
  let l := if blt then v₃ else v₁
  let Tsrc := pentagonTriang s; let Tdst := pentagonTriang (s + 1)
  let cSrc := triIdx Tsrc (sortTri (3 * s) (3 * s + 3) (3 * s + 4))
  let cDst := triIdx Tdst (sortTri (3 * s) (3 * s + 3) (3 * s + 4))
  let m (r₀ r₁ r₂ c₀ c₁ c₂ : Fin 3) (sgn : ℤ) : ℤ × ℤ × ℤ :=
    if r == r₀ && col == c₀ then (0, 0, 1)
    else if r == r₁ && col == c₁ then (1, 0, 0)
    else if r == r₁ && col == c₂ then (0, sgn, 0)
    else if r == r₂ && col == c₁ then (0, -sgn, 0)
    else if r == r₂ && col == c₂ then (1, 0, 0)
    else (0, 0, 0)
  if isFw then
    m cDst (triIdx Tdst (sortTri i j l)) (triIdx Tdst (sortTri j k l))
      cSrc (triIdx Tsrc (sortTri i j k)) (triIdx Tsrc (sortTri i k l)) 1
  else
    m cDst (triIdx Tdst (sortTri i j k)) (triIdx Tdst (sortTri i k l))
      cSrc (triIdx Tsrc (sortTri i j l)) (triIdx Tsrc (sortTri j k l)) (-1)

private theorem lhsCoeff5_eq_rhsCoeff5 :
    ∀ (s : Fin 5) (blt : Bool) (r col : Fin 3),
      lhsCoeff5 s (3 * s) (3 * s + 1) (3 * s + 2) (3 * s + 3) true blt r col =
        rhsCoeff5 s (3 * s) (3 * s + 1) (3 * s + 2) (3 * s + 3) true blt r col ∧
      lhsCoeff5 s (3 * s + 1) (3 * s + 2) (3 * s + 3) (3 * s) false blt r col =
        rhsCoeff5 s (3 * s + 1) (3 * s + 2) (3 * s + 3) (3 * s) false blt r col ∧
      lhsCoeff5 s (3 * s + 2) (3 * s + 3) (3 * s) (3 * s + 1) true blt r col =
        rhsCoeff5 s (3 * s + 2) (3 * s + 3) (3 * s) (3 * s + 1) true blt r col ∧
      lhsCoeff5 s (3 * s + 3) (3 * s) (3 * s + 1) (3 * s + 2) false blt r col =
        rhsCoeff5 s (3 * s + 3) (3 * s) (3 * s + 1) (3 * s + 2) false blt r col := by
  decide

private def evalCoeff5 (cv sv : ℂ) (p : ℤ × ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) * cv + (p.2.1 : ℂ) * sv + (p.2.2 : ℂ)

private lemma orthogFromMinVerts_eq_lhsCoeff5 (s : Fin 5) (z : Fin 5 → ℝ)
    (i v₁ k v₃ : Fin 5) (hiv₁ : i ≠ v₁) (hv₁k : v₁ ≠ k) (hki : k ≠ i)
    (hkv₃ : k ≠ v₃) (hv₃i : v₃ ≠ i) (hv₁v₃ : v₁ ≠ v₃) (isFw : Bool) (r col : Fin 3) :
    let j := if z v₁ < z v₃ then v₁ else v₃
    let l := if z v₁ < z v₃ then v₃ else v₁
    let isIJKL := if z v₁ < z v₃ then true else false
    let q := quadTypeOf isIJKL (z j) (z k) (z l)
    orthogFromMinVerts z i v₁ k v₃ hiv₁ hv₁k hki hkv₃ hv₃i hv₁v₃ isFw
      (triBasisInd ℂ (pentBasis5 s col)) (pentBasis5 (s + 1) r) =
    evalCoeff5 (kCos q (z i) (z j) (z k) (z l)) (kSin q (z i) (z j) (z k) (z l))
      (lhsCoeff5 s i v₁ k v₃ isFw (decide (z v₁ < z v₃)) r col) := by
  dsimp only [orthogFromMinVerts, lhsCoeff5, evalCoeff5, LinearMap.coe_mk, AddHom.coe_mk]
  cases isFw <;> by_cases hlt : z v₁ < z v₃ <;>
    simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;>
    { generalize kCos _ _ _ _ _ = cv
      generalize kSin _ _ _ _ _ = sv
      simp only [pentBasis5, triBasisInd_def, mk_eq_iff_triCycEq5, Bool.or_eq_true]
      split_ifs <;> simp_all <;> ring }

private lemma stepMatrixFromVerts_eq_rhsCoeff5 (s : Fin 5) (z : Fin 5 → ℝ)
    (i v₁ k v₃ : Fin 5) (isFw : Bool) (r col : Fin 3) :
    let j := if z v₁ < z v₃ then v₁ else v₃
    let l := if z v₁ < z v₃ then v₃ else v₁
    let isIJKL := if z v₁ < z v₃ then true else false
    let q := quadTypeOf isIJKL (z j) (z k) (z l)
    stepMatrixFromVerts s i v₁ k v₃ isFw z r col =
    evalCoeff5 (kCos q (z i) (z j) (z k) (z l)) (kSin q (z i) (z j) (z k) (z l))
      (rhsCoeff5 s i v₁ k v₃ isFw (decide (z v₁ < z v₃)) r col) := by
  rw [stepMatrixFromVerts_def]
  dsimp only [rhsCoeff5, evalCoeff5]
  cases isFw <;> by_cases hlt : z v₁ < z v₃ <;>
    simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;>
    { generalize kCos _ _ _ _ _ = cv
      generalize kSin _ _ _ _ _ = sv
      simp only [flipMat3_apply, Bool.and_eq_true, beq_iff_eq]
      split_ifs <;> simp_all }

private theorem orthog_step5_matrix_entry (s : Fin 5) (z : Fin 5 → ℝ) (r col : Fin 3) :
    orthogQuadOp z (3 * s) (3 * s + 1) (3 * s + 2) (3 * s + 3)
      (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
      (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
      (triBasisInd ℂ (pentBasis5 s col)) (pentBasis5 (s + 1) r) =
    pentagonStepMatrix s z r col := by
  have hdec := lhsCoeff5_eq_rhsCoeff5 s
  dsimp only [orthogQuadOp, pentagonStepMatrix_def]
  split_ifs
  · rw [orthogFromMinVerts_eq_lhsCoeff5, stepMatrixFromVerts_eq_rhsCoeff5,
      (hdec (decide _) r col).1]
  · rw [orthogFromMinVerts_eq_lhsCoeff5, stepMatrixFromVerts_eq_rhsCoeff5,
      (hdec (decide _) r col).2.1]
  · rw [orthogFromMinVerts_eq_lhsCoeff5, stepMatrixFromVerts_eq_rhsCoeff5,
      (hdec (decide _) r col).2.2.1]
  · rw [orthogFromMinVerts_eq_lhsCoeff5, stepMatrixFromVerts_eq_rhsCoeff5,
      (hdec (decide _) r col).2.2.2]

private noncomputable def oStep5 (z : Fin 5 → ℝ) (s : Fin 5) :
    (OrientedTriangle (Fin 5) → ℂ) →ₗ[ℂ] (OrientedTriangle (Fin 5) → ℂ) :=
  orthogQuadOp z (3 * s) (3 * s + 1) (3 * s + 2) (3 * s + 3)
    (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
    (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)

private def inPentBasis5 (s : Fin 5) (x : OrientedTriangle (Fin 5)) : Prop :=
  x = pentBasis5 s 0 ∨ x = pentBasis5 s 1 ∨ x = pentBasis5 s 2

private def inP10 (x : OrientedTriangle (Fin 5)) : Prop :=
  x = OrientedTriangle.mk 0 1 2 (by decide) (by decide) (by decide) ∨
  x = OrientedTriangle.mk 0 1 3 (by decide) (by decide) (by decide) ∨
  x = OrientedTriangle.mk 0 1 4 (by decide) (by decide) (by decide) ∨
  x = OrientedTriangle.mk 0 2 3 (by decide) (by decide) (by decide) ∨
  x = OrientedTriangle.mk 0 2 4 (by decide) (by decide) (by decide) ∨
  x = OrientedTriangle.mk 0 3 4 (by decide) (by decide) (by decide) ∨
  x = OrientedTriangle.mk 1 2 3 (by decide) (by decide) (by decide) ∨
  x = OrientedTriangle.mk 1 2 4 (by decide) (by decide) (by decide) ∨
  x = OrientedTriangle.mk 1 3 4 (by decide) (by decide) (by decide) ∨
  x = OrientedTriangle.mk 2 3 4 (by decide) (by decide) (by decide)

private lemma inPentBasis5_mk (s a b c : Fin 5) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) :
    inPentBasis5 s (OrientedTriangle.mk a b c h1 h2 h3) ↔
      (triCycEq5 (a, b, c) (pentagonTriang s 0) ||
        triCycEq5 (a, b, c) (pentagonTriang s 1) ||
        triCycEq5 (a, b, c) (pentagonTriang s 2)) = true := by
  simp only [inPentBasis5, pentBasis5, mk_eq_iff_triCycEq5, Bool.or_eq_true]
  tauto

private lemma pentBasis5_keep (s : Fin 5) (x : OrientedTriangle (Fin 5))
    (hx : inPentBasis5 s x)
    (hne_a : x ≠ OrientedTriangle.mk (3 * s) (3 * s + 1) (3 * s + 2)
      (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide))
    (hne_b : x ≠ OrientedTriangle.mk (3 * s) (3 * s + 2) (3 * s + 3)
      (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)) :
    inPentBasis5 (s + 1) x := by
  rcases hx with rfl | rfl | rfl <;>
    { simp only [pentBasis5, ne_eq, mk_eq_iff_triCycEq5, inPentBasis5_mk] at hne_a hne_b ⊢
      revert s hne_a hne_b
      decide }

private lemma pentBasis5_new1_in (s : Fin 5) :
    inPentBasis5 (s + 1) (OrientedTriangle.mk (3 * s) (3 * s + 1) (3 * s + 3)
      (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)) := by
  rw [inPentBasis5_mk]; revert s; decide

private lemma pentBasis5_new2_in (s : Fin 5) :
    inPentBasis5 (s + 1) (OrientedTriangle.mk (3 * s + 1) (3 * s + 2) (3 * s + 3)
      (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)) := by
  rw [inPentBasis5_mk]; revert s; decide

private theorem orthog_step5_supp (s : Fin 5) (z : Fin 5 → ℝ)
    (g : OrientedTriangle (Fin 5) → ℂ)
    (hg : ∀ x, ¬inPentBasis5 s x → g x = 0)
    (t : OrientedTriangle (Fin 5))
    (ht : ¬inPentBasis5 (s + 1) t) :
    oStep5 z s g t = 0 := by
  obtain ⟨hzero, hout⟩ := orthogQuadOp_outside_and_zero z
    (3 * s) (3 * s + 1) (3 * s + 2) (3 * s + 3)
    (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
    (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide) g t
  have h1'_in := pentBasis5_new1_in s
  have h2'_in := pentBasis5_new2_in s
  have d01 : 3 * s ≠ 3 * s + 1 := by fin_cases s <;> decide
  have d12 : 3 * s + 1 ≠ 3 * s + 2 := by fin_cases s <;> decide
  have d20 : 3 * s + 2 ≠ 3 * s := by fin_cases s <;> decide
  have d23 : 3 * s + 2 ≠ 3 * s + 3 := by fin_cases s <;> decide
  have d30 : 3 * s + 3 ≠ 3 * s := by fin_cases s <;> decide
  have d13 : 3 * s + 1 ≠ 3 * s + 3 := by fin_cases s <;> decide
  have hne1' : t ≠ OrientedTriangle.mk (3 * s) (3 * s + 1) (3 * s + 3) d01 d13 d30 :=
    fun h ↦ ht (h ▸ h1'_in)
  have hne2' : t ≠ OrientedTriangle.mk (3 * s + 1) (3 * s + 2) (3 * s + 3) d12 d23 d13.symm :=
    fun h ↦ ht (h ▸ h2'_in)
  change orthogQuadOp z (3 * s) (3 * s + 1) (3 * s + 2) (3 * s + 3) d01 d12 d20 d23 d30 d13 g t = 0
  by_cases hor : t = OrientedTriangle.mk (3 * s) (3 * s + 1) (3 * s + 2) d01 d12 d20 ∨
      t = OrientedTriangle.mk (3 * s) (3 * s + 2) (3 * s + 3) d20.symm d23 d30
  · exact hzero ⟨hne1', hne2'⟩ hor
  · rw [not_or] at hor
    rw [hout ⟨hor.1, hor.2, hne1', hne2'⟩]
    exact hg t fun ht_s ↦ ht (pentBasis5_keep s t ht_s hor.1 hor.2)

private theorem orthog_step5_mulVec (s : Fin 5) (z : Fin 5 → ℝ)
    (g : OrientedTriangle (Fin 5) → ℂ)
    (hg : ∀ x, ¬inPentBasis5 s x → g x = 0)
    (r : Fin 3) :
    oStep5 z s g (pentBasis5 (s + 1) r) =
      (pentagonStepMatrix s z).mulVec (fun k ↦ g (pentBasis5 s k)) r := by
  have hg_eq : g = ∑ k : Fin 3, g (pentBasis5 s k) • triBasisInd ℂ (pentBasis5 s k) := by
    ext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, triBasisInd_def, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hx : inPentBasis5 s x
    · rcases hx with rfl | rfl | rfl
      · rw [Fin.sum_univ_three]
        simp [(pentBasis5_injective s).ne (by decide : (0 : Fin 3) ≠ 1),
          (pentBasis5_injective s).ne (by decide : (0 : Fin 3) ≠ 2)]
      · rw [Fin.sum_univ_three]
        simp [(pentBasis5_injective s).ne (by decide : (1 : Fin 3) ≠ 0),
          (pentBasis5_injective s).ne (by decide : (1 : Fin 3) ≠ 2)]
      · rw [Fin.sum_univ_three]
        simp [(pentBasis5_injective s).ne (by decide : (2 : Fin 3) ≠ 0),
          (pentBasis5_injective s).ne (by decide : (2 : Fin 3) ≠ 1)]
    · rw [hg x hx, eq_comm]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun heq ↦
        False.elim (hx (heq ▸ by fin_cases k <;> simp [inPentBasis5]))
  change (oStep5 z s) g (pentBasis5 (s + 1) r) = _
  conv_lhs => rw [hg_eq]
  rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact congrArg (· * g (pentBasis5 s k)) (orthog_step5_matrix_entry s z r k)

private noncomputable def pushTri5' {m : ℕ} (v : Fin 5 → Fin m) (hv : Function.Injective v)
    (t : OrientedTriangle (Fin 5)) : OrientedTriangle (Fin m) :=
  let h0 := t.exists_mk
  let a := h0.choose; let b := h0.choose_spec.choose; let c := h0.choose_spec.choose_spec.choose
  let hab := h0.choose_spec.choose_spec.choose_spec.choose
  let hbc := h0.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hca := h0.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  OrientedTriangle.mk (v a) (v b) (v c) (hv.ne hab) (hv.ne hbc) (hv.ne hca)

private lemma pushTri5'_mk {m : ℕ} (v : Fin 5 → Fin m) (hv : Function.Injective v)
    (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    pushTri5' v hv (OrientedTriangle.mk a b c hab hbc hca) =
      OrientedTriangle.mk (v a) (v b) (v c) (hv.ne hab) (hv.ne hbc) (hv.ne hca) := by
  unfold pushTri5'
  set h0 := (OrientedTriangle.mk a b c hab hbc hca).exists_mk
  have ht : OrientedTriangle.mk a b c hab hbc hca =
      OrientedTriangle.mk h0.choose h0.choose_spec.choose h0.choose_spec.choose_spec.choose _ _ _ :=
    h0.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact (pentagon_mk_eq_iff hv _ _ _ _ _ _).mpr ht.symm

private lemma pushTri5'_injective {m : ℕ} (v : Fin 5 → Fin m) (hv : Function.Injective v) :
    Function.Injective (pushTri5' v hv) := by
  intro t₁ t₂ heq
  rcases t₁.exists_mk with ⟨a₁, b₁, c₁, h1, h2, h3, rfl⟩
  rcases t₂.exists_mk with ⟨a₂, b₂, c₂, h4, h5, h6, rfl⟩
  rw [pushTri5'_mk, pushTri5'_mk] at heq
  exact (pentagon_mk_eq_iff hv h1 h2 h3 h4 h5 h6).mp heq

private lemma pullback_orthogQuadOp {m : ℕ} (ζ : Fin m → ℝ) (v : Fin 5 → Fin m)
    (hv : Function.Injective v) (a b c d : Fin 5)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hcd : c ≠ d) (hda : d ≠ a) (hbd : b ≠ d)
    (f : OrientedTriangle (Fin m) → ℂ) (t : OrientedTriangle (Fin 5)) :
    orthogQuadOp ζ (v a) (v b) (v c) (v d)
      (hv.ne hab) (hv.ne hbc) (hv.ne hca) (hv.ne hcd) (hv.ne hda) (hv.ne hbd) f
      (pushTri5' v hv t) =
    orthogQuadOp (ζ ∘ v) a b c d hab hbc hca hcd hda hbd
      (fun x ↦ f (pushTri5' v hv x)) t := by
  rcases t.exists_mk with ⟨x, y, z, hx, hy, hz, rfl⟩
  have pb_min : ∀ (i v₁ k v₃ : Fin 5) (h1 : i ≠ v₁) (h2 : v₁ ≠ k) (h3 : k ≠ i)
      (h4 : k ≠ v₃) (h5 : v₃ ≠ i) (h6 : v₁ ≠ v₃) (isFw : Bool),
      orthogFromMinVerts ζ (v i) (v v₁) (v k) (v v₃)
        (hv.ne h1) (hv.ne h2) (hv.ne h3) (hv.ne h4) (hv.ne h5) (hv.ne h6) isFw f
        (pushTri5' v hv (OrientedTriangle.mk x y z hx hy hz)) =
      orthogFromMinVerts (ζ ∘ v) i v₁ k v₃ h1 h2 h3 h4 h5 h6 isFw
        (fun w ↦ f (pushTri5' v hv w)) (OrientedTriangle.mk x y z hx hy hz) := by
    intro i v₁ k v₃ h1 h2 h3 h4 h5 h6 isFw
    dsimp only [orthogFromMinVerts, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
    cases isFw <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (by_cases hlt : ζ (v v₁) < ζ (v v₃) <;>
        simp only [hlt, ↓reduceIte, pushTri5'_mk, orientedTriangle_mk_eq_mk_iff, hv.eq_iff])
  unfold orthogQuadOp
  simp only [Function.comp_apply]
  split_ifs <;> exact pb_min _ _ _ _ _ _ _ _ _ _ _

/-- Relation III (`rel:5_cycle`) for `orthogFlipMatrix`: the 5-step product around any
`IsPentagonCycle` equals the identity matrix. -/
theorem orthogFlipMatrix_pentagon {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    (H : Fin 5 → FlipTriangulation n outer) (v : Fin 5 → Fin (n + 3))
    (hp : IsPentagonCycle H v) :
    orthogFlipMatrix ζ ⟨_, _, _, _, hp.2 4⟩ *
      orthogFlipMatrix ζ ⟨_, _, _, _, hp.2 3⟩ *
      orthogFlipMatrix ζ ⟨_, _, _, _, hp.2 2⟩ *
      orthogFlipMatrix ζ ⟨_, _, _, _, hp.2 1⟩ *
      orthogFlipMatrix ζ ⟨_, _, _, _, hp.2 0⟩ = 1 := by
  let h0 : IsSingleFlip (H 0) (H 1) := ⟨_, _, _, _, hp.2 0⟩
  let h1 : IsSingleFlip (H 1) (H 2) := ⟨_, _, _, _, hp.2 1⟩
  let h2 : IsSingleFlip (H 2) (H 3) := ⟨_, _, _, _, hp.2 2⟩
  let h3 : IsSingleFlip (H 3) (H 4) := ⟨_, _, _, _, hp.2 3⟩
  let h4 : IsSingleFlip (H 4) (H 0) := ⟨_, _, _, _, hp.2 4⟩
  change matOfAmbientOp (H 4) (H 0) (orthogSingleFlipOp ζ h4) *
      matOfAmbientOp (H 3) (H 4) (orthogSingleFlipOp ζ h3) *
      matOfAmbientOp (H 2) (H 3) (orthogSingleFlipOp ζ h2) *
      matOfAmbientOp (H 1) (H 2) (orthogSingleFlipOp ζ h1) *
      matOfAmbientOp (H 0) (H 1) (orthogSingleFlipOp ζ h0) = 1
  rw [matOfAmbientOp_comp (H 3) (H 4) (H 0) _ _ (orthogSingleFlipOp_supp ζ hζ h3),
    matOfAmbientOp_comp (H 2) (H 3) (H 0) _ _ (orthogSingleFlipOp_supp ζ hζ h2),
    matOfAmbientOp_comp (H 1) (H 2) (H 0) _ _ (orthogSingleFlipOp_supp ζ hζ h1),
    matOfAmbientOp_comp (H 0) (H 1) (H 0) _ _ (orthogSingleFlipOp_supp ζ hζ h0)]
  apply matOfAmbientOp_id_of_eq_on (H 0)
  intro f hf t ht_in
  have hv := hp.1
  let qOp (s : Fin 5) := orthogQuadOp ζ (v (3 * s)) (v (3 * s + 1)) (v (3 * s + 2))
    (v (3 * s + 3))
    (hv.ne (by fin_cases s <;> decide)) (hv.ne (by fin_cases s <;> decide))
    (hv.ne (by fin_cases s <;> decide)) (hv.ne (by fin_cases s <;> decide))
    (hv.ne (by fin_cases s <;> decide)) (hv.ne (by fin_cases s <;> decide))
  change (orthogSingleFlipOp ζ h4
    (orthogSingleFlipOp ζ h3
      (orthogSingleFlipOp ζ h2
        (orthogSingleFlipOp ζ h1
          (orthogSingleFlipOp ζ h0 f))))) t = f t
  rw [orthogSingleFlipOp_eq_quad ζ hζ h0 (hp.2 0) (hv.ne (by decide)) (hv.ne (by decide))
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide)),
    orthogSingleFlipOp_eq_quad ζ hζ h1 (hp.2 1) (hv.ne (by decide)) (hv.ne (by decide))
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide)),
    orthogSingleFlipOp_eq_quad ζ hζ h2 (hp.2 2) (hv.ne (by decide)) (hv.ne (by decide))
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide)),
    orthogSingleFlipOp_eq_quad ζ hζ h3 (hp.2 3) (hv.ne (by decide)) (hv.ne (by decide))
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide)),
    orthogSingleFlipOp_eq_quad ζ hζ h4 (hp.2 4) (hv.ne (by decide)) (hv.ne (by decide))
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))]
  obtain ⟨_, _, _, hdisj⟩ := pentagonCycle_active_and_disjoint hp
  by_cases ht_act : t = pushTri5' v hv (pentBasis5 0 0) ∨
      t = pushTri5' v hv (pentBasis5 0 1) ∨
      t = pushTri5' v hv (pentBasis5 0 2)
  · have hpb : ∀ (s : Fin 5) (g : OrientedTriangle (Fin (n + 3)) → ℂ),
        (fun x ↦ qOp s g (pushTri5' v hv x)) = oStep5 (ζ ∘ v) s (fun x ↦ g (pushTri5' v hv x)) :=
      fun s g ↦ funext fun x ↦ pullback_orthogQuadOp ζ v hv _ _ _ _ _ _ _ _ _ _ g x
    let g0 : OrientedTriangle (Fin 5) → ℂ :=
      ∑ k : Fin 3, f (pushTri5' v hv (pentBasis5 0 k)) • triBasisInd ℂ (pentBasis5 0 k)
    have hg0_supp : ∀ x, ¬inPentBasis5 0 x → g0 x = 0 := fun x hx ↦ by
      simp only [g0, Finset.sum_apply, Pi.smul_apply, triBasisInd_def, smul_eq_mul]
      exact Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _
        (ite_eq_right_iff.mpr fun heq ↦
          False.elim (hx (heq ▸ by fin_cases k <;> simp [inPentBasis5])))
    let g1 := oStep5 (ζ ∘ v) 0 g0; let g2 := oStep5 (ζ ∘ v) 1 g1
    let g3 := oStep5 (ζ ∘ v) 2 g2; let g4 := oStep5 (ζ ∘ v) 3 g3
    have hg1_supp := orthog_step5_supp 0 (ζ ∘ v) g0 hg0_supp
    have hg2_supp := orthog_step5_supp 1 (ζ ∘ v) g1 hg1_supp
    have hg3_supp := orthog_step5_supp 2 (ζ ∘ v) g2 hg2_supp
    have hg4_supp := orthog_step5_supp 3 (ζ ∘ v) g3 hg3_supp
    have h_eq_on_ccw : ∀ x : OrientedTriangle (Fin 5),
        (∃ a b c : Fin 5, ∃ (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a),
          x = OrientedTriangle.mk a b c h1 h2 h3 ∧
          (inPentBasis5 0 x ∨ s(1, 3) ∈ x.edges ∨ s(1, 4) ∈ x.edges ∨ s(2, 4) ∈ x.edges)) →
        f (pushTri5' v hv x) = g0 x := by
      rintro x ⟨a, b, c, h1, h2, h3, rfl, hcases⟩
      rcases hcases with hin | he
      · rcases hin with heq | heq | heq <;> rw [heq] <;>
          simp [g0, Fin.sum_univ_three, triBasisInd_def, (pentBasis5_injective 0).eq_iff]
      · rw [hg0_supp _ (by
          rcases he with h13 | h14 | h24 <;> intro hm
          · rcases hm with heq | heq | heq <;>
              exact absurd (heq ▸ h13) (by simp [pentBasis5, pentagonTriang_apply])
          · rcases hm with heq | heq | heq <;>
              exact absurd (heq ▸ h14) (by simp [pentBasis5, pentagonTriang_apply])
          · rcases hm with heq | heq | heq <;>
              exact absurd (heq ▸ h24) (by simp [pentBasis5, pentagonTriang_apply]))]
        apply hf; intro hm_in
        rw [pushTri5'_mk v hv a b c h1 h2 h3] at hm_in
        have hs0 : IsFlipPair (H 0).tri (H 1).tri (v 0) (v 1) (v 2) (v 3) := hp.2 0
        have hs1 : IsFlipPair (H 1).tri (H 2).tri (v 3) (v 4) (v 0) (v 1) := hp.2 1
        have hs4 : IsFlipPair (H 4).tri (H 0).tri (v 2) (v 3) (v 4) (v 0) := hp.2 4
        rcases he with h13 | h14 | h24
        · have hed : s(v 1, v 3) ∈
              (OrientedTriangle.mk (v a) (v b) (v c) (hv.ne h1) (hv.ne h2) (hv.ne h3)).edges := by
            rcases (OrientedTriangle.mk_mem_edges_iff _ (1 : Fin 5) 3).mp h13 with hd | hd
            · exact (OrientedTriangle.mk_mem_edges_iff _ _ _).mpr (Or.inl (by
                simp only [OrientedTriangle.hasDirectedEdge_mk, hv.eq_iff] at hd ⊢; exact hd))
            · exact (OrientedTriangle.mk_mem_edges_iff _ _ _).mpr (Or.inr (by
                simp only [OrientedTriangle.hasDirectedEdge_mk, hv.eq_iff] at hd ⊢; exact hd))
          exact isFlipPair_notMem_edges_and_tris hs0 ((H 0).tri.tri_edges_subset _ hm_in hed)
        · have hed : s(v 1, v 4) ∈
              (OrientedTriangle.mk (v a) (v b) (v c) (hv.ne h1) (hv.ne h2) (hv.ne h3)).edges := by
            rcases (OrientedTriangle.mk_mem_edges_iff _ (1 : Fin 5) 4).mp h14 with hd | hd
            · exact (OrientedTriangle.mk_mem_edges_iff _ _ _).mpr (Or.inl (by
                simp only [OrientedTriangle.hasDirectedEdge_mk, hv.eq_iff] at hd ⊢; exact hd))
            · exact (OrientedTriangle.mk_mem_edges_iff _ _ _).mpr (Or.inr (by
                simp only [OrientedTriangle.hasDirectedEdge_mk, hv.eq_iff] at hd ⊢; exact hd))
          have hnot1 : s(v 4, v 1) ∉ (H 1).tri.edges := isFlipPair_notMem_edges_and_tris hs1
          have he0 := hs0.inter_edges_eq_erase
          have hne_02 : s(v 1, v 4) ≠ s(v 0, v 2) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
            · exact (by decide : (1 : Fin 5) ≠ 0) (hv h')
            · exact (by decide : (1 : Fin 5) ≠ 2) (hv h')
          have hmi : s(v 1, v 4) ∈ (H 0).tri.edges ∩ (H 1).tri.edges :=
            he0.symm ▸ Finset.mem_erase.mpr ⟨hne_02, (H 0).tri.tri_edges_subset _ hm_in hed⟩
          exact hnot1 (Sym2.eq_swap ▸ (Finset.mem_inter.mp hmi).2)
        · have hed : s(v 2, v 4) ∈
              (OrientedTriangle.mk (v a) (v b) (v c) (hv.ne h1) (hv.ne h2) (hv.ne h3)).edges := by
            rcases (OrientedTriangle.mk_mem_edges_iff _ (2 : Fin 5) 4).mp h24 with hd | hd
            · exact (OrientedTriangle.mk_mem_edges_iff _ _ _).mpr (Or.inl (by
                simp only [OrientedTriangle.hasDirectedEdge_mk, hv.eq_iff] at hd ⊢; exact hd))
            · exact (OrientedTriangle.mk_mem_edges_iff _ _ _).mpr (Or.inr (by
                simp only [OrientedTriangle.hasDirectedEdge_mk, hv.eq_iff] at hd ⊢; exact hd))
          have he4 := hs4.inter_edges_eq_erase
          have hm4 : s(v 2, v 4) ∈ (H 4).tri.edges := by
            rcases (isFlipPair_iff _ _ _ _ _ _).mp hs4 with ⟨_, _, _, _, _, _, -, -, ht2, -⟩
            exact (H 4).tri.tri_edges_subset _ ht2 (by simp)
          have hmi : s(v 2, v 4) ∈ (H 4).tri.edges ∩ (H 0).tri.edges :=
            Finset.mem_inter.mpr ⟨hm4, (H 0).tri.tri_edges_subset _ hm_in hed⟩
          rw [he4] at hmi
          exact (Finset.mem_erase.mp hmi).1 rfl
    have hP10_init : ∀ x, inP10 x → f (pushTri5' v hv x) = g0 x := by
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact h_eq_on_ccw _ ⟨_, _, _, _, _, _, rfl, by simp [inPentBasis5, pentBasis5,
          pentagonTriang_apply]⟩
    have hP10_step : ∀ (s : Fin 5) (f₁ f₂ : OrientedTriangle (Fin 5) → ℂ),
        (∀ x, inP10 x → f₁ x = f₂ x) → ∀ x, inP10 x → oStep5 (ζ ∘ v) s f₁ x =
          oStep5 (ζ ∘ v) s f₂ x := by
      intro s f₁ f₂ hfg x hx
      have hmem4 : ∀ (i v₁ k v₃ : Fin 5) (h1 : i ≠ v₁) (h2 : v₁ ≠ k) (h3 : k ≠ i)
          (h4 : k ≠ v₃) (h5 : v₃ ≠ i) (h6 : v₁ ≠ v₃),
          (i = 3 * s ∧ v₁ = 3 * s + 1 ∧ k = 3 * s + 2 ∧ v₃ = 3 * s + 3) ∨
          (i = 3 * s + 1 ∧ v₁ = 3 * s + 2 ∧ k = 3 * s + 3 ∧ v₃ = 3 * s) ∨
          (i = 3 * s + 2 ∧ v₁ = 3 * s + 3 ∧ k = 3 * s ∧ v₃ = 3 * s + 1) ∨
          (i = 3 * s + 3 ∧ v₁ = 3 * s ∧ k = 3 * s + 1 ∧ v₃ = 3 * s + 2) →
          inP10 (OrientedTriangle.mk i v₁ k h1 h2 h3) ∧
          inP10 (OrientedTriangle.mk i k v₃ h3.symm h4 h5) ∧
          inP10 (OrientedTriangle.mk i v₁ v₃ h1 h6 h5) ∧
          inP10 (OrientedTriangle.mk v₁ k v₃ h2 h4 h6.symm) := by
        rintro i v₁ k v₃ h1 h2 h3 h4 h5 h6 (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> fin_cases s <;> simp [inP10]
      have hmin_congr : ∀ (i v₁ k v₃ : Fin 5) (h1 : i ≠ v₁) (h2 : v₁ ≠ k) (h3 : k ≠ i)
          (h4 : k ≠ v₃) (h5 : v₃ ≠ i) (h6 : v₁ ≠ v₃) (isFw : Bool),
          inP10 (OrientedTriangle.mk i v₁ k h1 h2 h3) ∧
          inP10 (OrientedTriangle.mk i k v₃ h3.symm h4 h5) ∧
          inP10 (OrientedTriangle.mk i v₁ v₃ h1 h6 h5) ∧
          inP10 (OrientedTriangle.mk v₁ k v₃ h2 h4 h6.symm) →
          orthogFromMinVerts (ζ ∘ v) i v₁ k v₃ h1 h2 h3 h4 h5 h6 isFw f₁ x =
            orthogFromMinVerts (ζ ∘ v) i v₁ k v₃ h1 h2 h3 h4 h5 h6 isFw f₂ x := by
        intro i v₁ k v₃ h1 h2 h3 h4 h5 h6 isFw ⟨hm1, hm2, hm3, hm4⟩
        have e1 := hfg _ hm1; have e2 := hfg _ hm2
        have e3 := hfg _ hm3; have e4 := hfg _ hm4; have ex := hfg x hx
        dsimp only [orthogFromMinVerts, LinearMap.coe_mk, AddHom.coe_mk]
        cases isFw <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          (by_cases hlt : (ζ ∘ v) v₁ < (ζ ∘ v) v₃ <;> simp only [hlt, ↓reduceIte]) <;>
          (split_ifs <;> simp only [e1, e2, e3, e4, ex])
      dsimp only [oStep5]; unfold orthogQuadOp
      split_ifs
      · exact hmin_congr _ _ _ _ _ _ _ _ _ _ _
          (hmem4 _ _ _ _ _ _ _ _ _ _ (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      · exact hmin_congr _ _ _ _ _ _ _ _ _ _ _
          (hmem4 _ _ _ _ _ _ _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
      · exact hmin_congr _ _ _ _ _ _ _ _ _ _ _
          (hmem4 _ _ _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
      · exact hmin_congr _ _ _ _ _ _ _ _ _ _ _
          (hmem4 _ _ _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))
    have hP10_all : ∀ x, inP10 x →
        oStep5 (ζ ∘ v) 4 (oStep5 (ζ ∘ v) 3 (oStep5 (ζ ∘ v) 2
          (oStep5 (ζ ∘ v) 1 (oStep5 (ζ ∘ v) 0 (fun y ↦ f (pushTri5' v hv y)))))) x =
          oStep5 (ζ ∘ v) 4 g4 x :=
      hP10_step 4 _ _ (hP10_step 3 _ _
        (hP10_step 2 _ _ (hP10_step 1 _ _ (hP10_step 0 _ _ hP10_init))))
    have h_vec : ∀ r : Fin 3,
        oStep5 (ζ ∘ v) 4 g4 (pentBasis5 0 r) = f (pushTri5' v hv (pentBasis5 0 r)) := by
      intro r
      have m0 := fun k ↦ orthog_step5_mulVec 0 (ζ ∘ v) g0 hg0_supp k
      have m1 := fun k ↦ orthog_step5_mulVec 1 (ζ ∘ v) g1 hg1_supp k
      have m2 := fun k ↦ orthog_step5_mulVec 2 (ζ ∘ v) g2 hg2_supp k
      have m3 := fun k ↦ orthog_step5_mulVec 3 (ζ ∘ v) g3 hg3_supp k
      have m4 := orthog_step5_mulVec 4 (ζ ∘ v) g4 hg4_supp r
      have h41 : (4 : Fin 5) + 1 = 0 := by decide
      change oStep5 (ζ ∘ v) 4 g4 (pentBasis5 ((4 : Fin 5) + 1) r) = _
      rw [h41] at m4 ⊢
      rw [m4, show (fun k ↦ g4 (pentBasis5 4 k)) =
          (pentagonStepMatrix 3 (ζ ∘ v)).mulVec (fun k ↦ g3 (pentBasis5 3 k)) from funext m3,
        show (fun k ↦ g3 (pentBasis5 3 k)) =
          (pentagonStepMatrix 2 (ζ ∘ v)).mulVec (fun k ↦ g2 (pentBasis5 2 k)) from funext m2,
        show (fun k ↦ g2 (pentBasis5 2 k)) =
          (pentagonStepMatrix 1 (ζ ∘ v)).mulVec (fun k ↦ g1 (pentBasis5 1 k)) from funext m1,
        show (fun k ↦ g1 (pentBasis5 1 k)) =
          (pentagonStepMatrix 0 (ζ ∘ v)).mulVec (fun k ↦ g0 (pentBasis5 0 k)) from funext m0]
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      change (pentagonProduct (ζ ∘ v)).mulVec (fun k ↦ g0 (pentBasis5 0 k)) r = _
      rw [pentagon_product_eq_one (hζ.comp hv), Matrix.one_mulVec]
      exact (hP10_init (pentBasis5 0 r)
        (by fin_cases r <;> simp [inP10, pentBasis5, pentagonTriang_apply])).symm
    have eval_at : ∀ r : Fin 3,
        qOp 4 (qOp 3 (qOp 2 (qOp 1 (qOp 0 f)))) (pushTri5' v hv (pentBasis5 0 r)) =
          f (pushTri5' v hv (pentBasis5 0 r)) := fun r ↦ by
      have hp5 : qOp 4 (qOp 3 (qOp 2 (qOp 1 (qOp 0 f)))) (pushTri5' v hv (pentBasis5 0 r)) =
          oStep5 (ζ ∘ v) 4
            (fun x ↦ qOp 3 (qOp 2 (qOp 1 (qOp 0 f))) (pushTri5' v hv x)) (pentBasis5 0 r) :=
        congrFun (hpb 4 (qOp 3 (qOp 2 (qOp 1 (qOp 0 f))))) (pentBasis5 0 r)
      rw [hp5, hpb 3, hpb 2, hpb 1, hpb 0,
        hP10_all (pentBasis5 0 r)
          (by fin_cases r <;> simp [inP10, pentBasis5, pentagonTriang_apply]),
        h_vec r]
    rcases ht_act with rfl | rfl | rfl
    exacts [eval_at 0, eval_at 1, eval_at 2]
  · let m012 := OrientedTriangle.mk (v 0) (v 1) (v 2)
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
    let m023 := OrientedTriangle.mk (v 0) (v 2) (v 3)
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
    let m034 := OrientedTriangle.mk (v 0) (v 3) (v 4)
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
    have ht_not : t ∉ ({m012, m023, m034} : Finset (OrientedTriangle (Fin (n + 3)))) := by
      intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      apply ht_act
      simpa [pentBasis5, pentagonTriang_apply, pushTri5'_mk, m012, m023, m034] using hm
    have hfix : ∀ (s : Fin 5) (g : OrientedTriangle (Fin (n + 3)) → ℂ), qOp s g t = g t := by
      intro s g
      obtain ⟨hn1, hn2, hn3, hn4⟩ := hdisj s t ht_in ht_not
      exact (orthogQuadOp_outside_and_zero ζ _ _ _ _ _ _ _ _ _ _ g t).2 ⟨hn1, hn2, hn3, hn4⟩
    rw [hfix 4, hfix 3, hfix 2, hfix 1, hfix 0]

/-- Relation IV (`rel:far_commute`) for `orthogFlipMatrix`: flips in disjoint pairs of triangles
commute. -/
theorem orthogFlipMatrix_far_commute {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₀ H₁ H₂ H₃ : FlipTriangulation n outer}
    (h1 : IsSingleFlip H₀ H₁) (h2 : IsSingleFlip H₁ H₃)
    (h3 : IsSingleFlip H₀ H₂) (h4 : IsSingleFlip H₂ H₃)
    (hsq : IsDisjointFlipSquare H₀ H₁ H₂ H₃) :
    orthogFlipMatrix ζ h2 * orthogFlipMatrix ζ h1 =
      orthogFlipMatrix ζ h4 * orthogFlipMatrix ζ h3 := by
  rw [orthogFlipMatrix, orthogFlipMatrix, orthogFlipMatrix, orthogFlipMatrix,
    matOfAmbientOp_comp H₀ H₁ H₃ _ _ (orthogSingleFlipOp_supp ζ hζ h1),
    matOfAmbientOp_comp H₀ H₂ H₃ _ _ (orthogSingleFlipOp_supp ζ hζ h3)]
  rcases hsq with ⟨u₁, v₁, w₁, z₁, u₂, v₂, w₂, z₂,
    huv1, hvw1, hwu1, hwz1, hzu1, huv2, hvw2, hwu2, hwz2, hzu2,
    hdisj, hp1, hp2, hp3, hp4⟩
  have hvz1 : v₁ ≠ z₁ := by
    rcases (isFlipPair_iff _ _ _ _ _ _).mp hp1 with ⟨_, _, _, _, _, hvz, -⟩; exact hvz
  have hvz2 : v₂ ≠ z₂ := by
    rcases (isFlipPair_iff _ _ _ _ _ _).mp hp3 with ⟨_, _, _, _, _, hvz, -⟩; exact hvz
  have hd8 := disjointFlipSquare_all_eight_disjoint
    (hvz1 := hvz1) (hvz2 := hvz2) hdisj hp1 hp2 hp3
  rw [orthogSingleFlipOp_eq_quad ζ hζ h1 hp1 huv1 hvw1 hwu1 hwz1 hzu1 hvz1,
    orthogSingleFlipOp_eq_quad ζ hζ h4 hp4 huv1 hvw1 hwu1 hwz1 hzu1 hvz1,
    orthogSingleFlipOp_eq_quad ζ hζ h2 hp2 huv2 hvw2 hwu2 hwz2 hzu2 hvz2,
    orthogSingleFlipOp_eq_quad ζ hζ h3 hp3 huv2 hvw2 hwu2 hwz2 hzu2 hvz2]
  congr 1
  ext f t
  change orthogQuadOp ζ u₂ v₂ w₂ z₂ _ _ _ _ _ _ (orthogQuadOp ζ u₁ v₁ w₁ z₁ _ _ _ _ _ _ f) t =
    orthogQuadOp ζ u₁ v₁ w₁ z₁ _ _ _ _ _ _ (orthogQuadOp ζ u₂ v₂ w₂ z₂ _ _ _ _ _ _ f) t
  have hloc : ∀ (a b c d : Fin (n + 3)) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
      (hcd : c ≠ d) (hda : d ≠ a) (hbd : b ≠ d),
      (∀ g x, x ∉ ({OrientedTriangle.mk a b c hab hbc hca,
          OrientedTriangle.mk a c d hca.symm hcd hda,
          OrientedTriangle.mk a b d hab hbd hda,
          OrientedTriangle.mk b c d hbc hcd hbd.symm} : Finset _) →
        orthogQuadOp ζ a b c d hab hbc hca hcd hda hbd g x = g x) ∧
      (∀ g₁ g₂, (∀ y ∈ ({OrientedTriangle.mk a b c hab hbc hca,
          OrientedTriangle.mk a c d hca.symm hcd hda,
          OrientedTriangle.mk a b d hab hbd hda,
          OrientedTriangle.mk b c d hbc hcd hbd.symm} : Finset _), g₁ y = g₂ y) →
        ∀ x ∈ ({OrientedTriangle.mk a b c hab hbc hca,
          OrientedTriangle.mk a c d hca.symm hcd hda,
          OrientedTriangle.mk a b d hab hbd hda,
          OrientedTriangle.mk b c d hbc hcd hbd.symm} : Finset _),
          orthogQuadOp ζ a b c d hab hbc hca hcd hda hbd g₁ x =
            orthogQuadOp ζ a b c d hab hbc hca hcd hda hbd g₂ x) := by
    intro a b c d hab hbc hca hcd hda hbd
    refine ⟨fun g x hx ↦ ?_, fun g₁ g₂ hg x hx ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact (orthogQuadOp_outside_and_zero ζ a b c d hab hbc hca hcd hda hbd g x).2
        ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩
    · have min_loc : ∀ (i v₁ k v₃ : Fin (n + 3)) (h1 : i ≠ v₁) (h2 : v₁ ≠ k) (h3 : k ≠ i)
          (h4 : k ≠ v₃) (h5 : v₃ ≠ i) (h6 : v₁ ≠ v₃) (isFw : Bool),
          g₁ (OrientedTriangle.mk i v₁ k h1 h2 h3) = g₂ (OrientedTriangle.mk i v₁ k h1 h2 h3) →
          g₁ (OrientedTriangle.mk i k v₃ h3.symm h4 h5) =
            g₂ (OrientedTriangle.mk i k v₃ h3.symm h4 h5) →
          g₁ (OrientedTriangle.mk i v₁ v₃ h1 h6 h5) = g₂ (OrientedTriangle.mk i v₁ v₃ h1 h6 h5) →
          g₁ (OrientedTriangle.mk v₁ k v₃ h2 h4 h6.symm) =
            g₂ (OrientedTriangle.mk v₁ k v₃ h2 h4 h6.symm) →
          orthogFromMinVerts ζ i v₁ k v₃ h1 h2 h3 h4 h5 h6 isFw g₁ x =
            orthogFromMinVerts ζ i v₁ k v₃ h1 h2 h3 h4 h5 h6 isFw g₂ x := by
        intro i v₁ k v₃ h1 h2 h3 h4 h5 h6 isFw e1 e2 e3 e4
        have ex := hg x hx
        dsimp only [orthogFromMinVerts, LinearMap.coe_mk, AddHom.coe_mk]
        cases isFw <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          (by_cases hlt : ζ v₁ < ζ v₃ <;> simp only [hlt, ↓reduceIte]) <;>
          (split_ifs <;> simp only [e1, e2, e3, e4, ex])
      have e_abc : g₁ (OrientedTriangle.mk a b c hab hbc hca) =
          g₂ (OrientedTriangle.mk a b c hab hbc hca) := hg _ (by simp)
      have e_acd : g₁ (OrientedTriangle.mk a c d hca.symm hcd hda) =
          g₂ (OrientedTriangle.mk a c d hca.symm hcd hda) := hg _ (by simp)
      have e_abd : g₁ (OrientedTriangle.mk a b d hab hbd hda) =
          g₂ (OrientedTriangle.mk a b d hab hbd hda) := hg _ (by simp)
      have e_bcd : g₁ (OrientedTriangle.mk b c d hbc hcd hbd.symm) =
          g₂ (OrientedTriangle.mk b c d hbc hcd hbd.symm) := hg _ (by simp)
      have c_bca : OrientedTriangle.mk b c a hbc hca hab =
          OrientedTriangle.mk a b c hab hbc hca :=
        (OrientedTriangle.mk_cyclic a b c hab hbc hca).symm
      have c_cab : OrientedTriangle.mk c a b hca hab hbc =
          OrientedTriangle.mk a b c hab hbc hca :=
        OrientedTriangle.mk_cyclic c a b hca hab hbc
      have c_cda : OrientedTriangle.mk c d a hcd hda hca.symm =
          OrientedTriangle.mk a c d hca.symm hcd hda :=
        (OrientedTriangle.mk_cyclic a c d hca.symm hcd hda).symm
      have c_dac : OrientedTriangle.mk d a c hda hca.symm hcd =
          OrientedTriangle.mk a c d hca.symm hcd hda :=
        OrientedTriangle.mk_cyclic d a c hda hca.symm hcd
      have c_bda : OrientedTriangle.mk b d a hbd hda hab =
          OrientedTriangle.mk a b d hab hbd hda :=
        (OrientedTriangle.mk_cyclic a b d hab hbd hda).symm
      have c_dab : OrientedTriangle.mk d a b hda hab hbd =
          OrientedTriangle.mk a b d hab hbd hda :=
        OrientedTriangle.mk_cyclic d a b hda hab hbd
      have c_cdb : OrientedTriangle.mk c d b hcd hbd.symm hbc =
          OrientedTriangle.mk b c d hbc hcd hbd.symm :=
        (OrientedTriangle.mk_cyclic b c d hbc hcd hbd.symm).symm
      have c_dbc : OrientedTriangle.mk d b c hbd.symm hbc hcd =
          OrientedTriangle.mk b c d hbc hcd hbd.symm :=
        OrientedTriangle.mk_cyclic d b c hbd.symm hbc hcd
      unfold orthogQuadOp; split_ifs
      · exact min_loc _ _ _ _ _ _ _ _ _ _ _ e_abc e_acd e_abd e_bcd
      · exact min_loc _ _ _ _ _ _ _ _ _ _ _ e_bcd (c_bda ▸ e_abd) (c_bca ▸ e_abc) (c_cda ▸ e_acd)
      · exact min_loc _ _ _ _ _ _ _ _ _ _ _ (c_cda ▸ e_acd) (c_cab ▸ e_abc) (c_cdb ▸ e_bcd)
          (c_dab ▸ e_abd)
      · exact min_loc _ _ _ _ _ _ _ _ _ _ _ (c_dab ▸ e_abd) (c_dbc ▸ e_bcd) (c_dac ▸ e_acd)
          e_abc
  obtain ⟨h1_out, h1_loc⟩ := hloc u₁ v₁ w₁ z₁ huv1 hvw1 hwu1 hwz1 hzu1 hvz1
  obtain ⟨h2_out, h2_loc⟩ := hloc u₂ v₂ w₂ z₂ huv2 hvw2 hwu2 hwz2 hzu2 hvz2
  exact comm_of_disjoint_support hd8 _ _ h1_out h1_loc h2_out h2_loc f t

/-! ### 4. Theorem 2.3: The Complex-Orthogonal Matrix Representation Functor $f'_{n+3}$ -/

/-- **Theorem 2.3** (`main-en.tex` L463--482): for any injective real parameter assignment
$\zeta : \mathrm{Fin}(n + 3) \to \mathbb{R}$, `orthogRepFunctor` is a groupoid functor
$f'_{n+3} : \overset{abc}{\mathcal{G}}^4_{n+3} \to \mathrm{GL}_{2n+1}(\mathbb{C})$ whose image
consists of complex-orthogonal matrices. -/
noncomputable def orthogRepFunctor {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ) :
    AbstractFlipGroupoid n outer ⥤
      SingleObj (Matrix.GeneralLinearGroup (Fin (2 * n + 1)) ℂ) :=
  AbstractFlipGroupoid.liftFunctor
    (fun _ ↦ SingleObj.star (Matrix.GeneralLinearGroup (Fin (2 * n + 1)) ℂ))
    (fun h ↦ orthogFlipGL ζ hζ h)
    (fun h ↦ Units.ext (orthogFlipMatrix_mul_symm ζ hζ h))
    (fun H v hp ↦ Units.ext (by
      simp only [SingleObj.comp_as_mul, SingleObj.id_as_one, Units.val_one]
      exact orthogFlipMatrix_pentagon ζ hζ H v hp))
    (fun h1 h2 h3 h4 hsq ↦ Units.ext (orthogFlipMatrix_far_commute ζ hζ h1 h2 h3 h4 hsq))

/-- Standard pairwise-distinct real parameters $\zeta_i = i + 1 \in \mathbb{R}$ matching
$1$-indexed labels $1, \dots, n + 3$ (as used in Appendix B, `main-en.tex` L834). -/
@[expose] def stdRealParams (n : ℕ) : Fin (n + 3) → ℝ := fun i ↦ (i.1 + 1 : ℝ)

theorem stdRealParams_injective (n : ℕ) : Function.Injective (stdRealParams n) := fun i j h ↦ by
  simp only [stdRealParams, add_left_inj, Nat.cast_inj] at h
  exact Fin.ext h

/-- Reversed matrix product $A_m \cdots A_1$ along a `FlipWord` (`main-en.tex` L465,
Equation `eq:wh`). -/
@[expose] noncomputable def orthogWordMatrixProduct {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) :
    ∀ {H₁ H₂ : FlipTriangulation n outer},
      FlipWord H₁ H₂ → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ
  | _, _, .nil _ => 1
  | _, _, .cons h w => orthogWordMatrixProduct ζ w * orthogFlipMatrix ζ h

/-- Formula (`eq:wh`, `main-en.tex` L465): evaluating `orthogRepFunctor` on a word
$g_1 \cdots g_m$ yields the reversed matrix product $A_m \cdots A_1$. -/
theorem orthogRepFunctor_ofWord_val {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂) :
    ((orthogRepFunctor ζ hζ).map (AbstractFlipGroupoid.ofWord w)).val =
      orthogWordMatrixProduct ζ w := by
  induction w with
  | nil _ => rfl
  | cons h w ih =>
    rw [AbstractFlipGroupoid.ofWord_cons, Functor.map_comp]
    change (orthogRepFunctor ζ hζ |>.map (AbstractFlipGroupoid.ofWord w)).val *
        ((orthogRepFunctor ζ hζ).map (AbstractFlipGroupoid.flipGen h)).val =
      orthogWordMatrixProduct ζ w * orthogFlipMatrix ζ h
    rw [ih]
    congr 1
    unfold orthogRepFunctor
    rw [AbstractFlipGroupoid.liftFunctor_map_flipGen]
    rfl

end Papers.arxiv_2606_20473

end
