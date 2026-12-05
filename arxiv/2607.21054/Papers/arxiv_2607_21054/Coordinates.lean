module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Masters, "Computations of
   $\tilde{A}_2$ Bruhat intervals via shadows", arXiv:2607.21054,
   https://arxiv.org/abs/2607.21054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21054.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Coxeter.Geometric.Sign

/-!
# Tunnels, Coordinate Systems, and Parity Involution on `Ã₂`

Formalizes reducedness of `γᵢ(n)` and `δⱼ(n)`, parity indicator `ε_k`, `γ`-tunnels, repaired
even-coordinate words `coordEvenWord` / `coordEven`, independent odd-`n` tunnel coordinate words
`coordOddWord` / `coordOdd`, regions `regionS0`/`regionS1`/`regionS2`, involution `coordInv`,
coordinate equivalence `coordOdd_eq_coordEven_coordInv`, unified `coord`, barycenter formulas,
right-multiplication table `coordStepEven`, unique coordinate bijections (`existsUnique_coordEven`,
`existsUnique_coordOdd`, `existsUnique_coord_even_and_odd`), and Section 5.1 tunnel inclusion
criteria (`Shadows.tex`, `arXiv:2607.21054`, Sections 3.1–3.3,
5.1; monotone tunnel galleries `Moves*` and odd-`n` tunnel galleries live in
`Papers.arxiv_2607_21054.TunnelGalleries`). Errata: `Shadows.tex:461, 463` (and lines 453,
457–458) print `δ₂(-n) δ_{1-n}(m)` and `δ₂(-n) γ_{2-n}(-m)` for `n < 0`; `coordEvenWord` uses
`δ₂(-n) δ_{n+1}(m)` and `δ₂(-n) γ_{n+2}(-m)` (mod 3).
-/

public section

namespace Papers.arxiv_2607_21054

private theorem zmod3_eq_cases (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem zmod3_evals : ((0 : ZMod 3) + 1 = 1) ∧ ((1 : ZMod 3) + 1 = 2) ∧
    ((2 : ZMod 3) + 1 = 0) ∧ ((0 : ZMod 3) + 2 = 2) ∧ ((1 : ZMod 3) + 2 = 0) ∧
    ((2 : ZMod 3) + 2 = 1) ∧ ((0 : ZMod 3) - 1 = 2) ∧ ((1 : ZMod 3) - 1 = 0) ∧
    ((2 : ZMod 3) - 1 = 1) ∧ ((3 : ZMod 3) = 0) ∧ ((6 : ZMod 3) = 0) ∧
    ((1 : ZMod 3) ≠ 0) ∧ ((2 : ZMod 3) ≠ 0) ∧ ((2 : ZMod 3) ≠ 1) ∧
    (((0 : ℤ) : ZMod 3) = 0) ∧ (((1 : ℤ) : ZMod 3) = 1) ∧ (((2 : ℤ) : ZMod 3) = 2) ∧
    (((4 : ℤ) : ZMod 3) = 1) ∧ (((-2 : ℤ) : ZMod 3) = 1) ∧ ((-1 : ZMod 3) = 2) ∧
    ((-2 : ZMod 3) = 1) := by decide

private theorem zmod6_ne : (1 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧
    (4 : ZMod 6) ≠ 0 ∧ (5 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) ≠ 1 ∧ (3 : ZMod 6) ≠ 1 ∧
    (4 : ZMod 6) ≠ 1 ∧ (5 : ZMod 6) ≠ 1 ∧ (3 : ZMod 6) ≠ 2 ∧ (4 : ZMod 6) ≠ 2 ∧
    (5 : ZMod 6) ≠ 2 ∧ (4 : ZMod 6) ≠ 3 ∧ (5 : ZMod 6) ≠ 3 ∧ (5 : ZMod 6) ≠ 4 := by decide

private theorem int_evals : ((0 : ℤ) ≤ 0) ∧ ((0 : ℤ) ≤ 1) ∧ ((0 : ℤ) ≤ 2) ∧ ((0 : ℤ) ≤ 3) ∧
    ((0 : ℤ) ≤ 4) ∧ ((0 : ℤ) ≤ 5) ∧ ((0 : ℤ) ≤ 6) ∧ ¬((0 : ℤ) ≤ -1) ∧ ¬((0 : ℤ) ≤ -2) ∧
    ¬((0 : ℤ) ≤ -3) ∧ ¬((0 : ℤ) ≤ -4) ∧ ¬((0 : ℤ) ≤ -5) ∧ ¬((0 : ℤ) ≤ -6) ∧
    ((0 : ℤ).toNat = 0) ∧ ((1 : ℤ).toNat = 1) ∧ ((2 : ℤ).toNat = 2) ∧ ((3 : ℤ).toNat = 3) ∧
    ((4 : ℤ).toNat = 4) ∧ ((5 : ℤ).toNat = 5) ∧ ((6 : ℤ).toNat = 6) ∧
    ((-(-1 : ℤ)).toNat = 1) ∧ ((-(-2 : ℤ)).toNat = 2) ∧ ((-(-3 : ℤ)).toNat = 3) ∧
    ((-(-4 : ℤ)).toNat = 4) ∧ ((-(-5 : ℤ)).toNat = 5) ∧ ((-(-6 : ℤ)).toNat = 6) := by decide

private theorem barycenter0_coords :
    barycenter0.1.ofLp 0 = 1 / 3 ∧ barycenter0.1.ofLp 1 = 0 ∧ barycenter0.1.ofLp 2 = -1 / 3 := by
  have hnf := (inner_barycenter_normalFormWord_zero 0 0).1 (by decide)
  simp only [normalFormWord_def, gammaWord_zero, deltaWord_zero, List.nil_append, cs.wordProd_nil,
    barycenter_one, Nat.cast_zero, zero_div, zero_add, show Even (0 : ℕ) by decide,
    ↓reduceIte] at hnf
  have := inner_rootBeta barycenter0; have := inner_rootAlphaBeta barycenter0
  have := E_sum_coords barycenter0; exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Reducedness of increasing and decreasing words -/

private theorem isReduced_gammaWord_zero (n : ℕ) : cs.IsReduced (gammaWord 0 n) := by
  have hne : (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 := by decide
  have hgeom0 (u : ZMod 3 →₀ ℝ) : coxeterMatrixATilde2.geometricReflection 0 u 0 =
      u 1 + u 2 - u 0 ∧ coxeterMatrixATilde2.geometricReflection 0 u 1 = u 1 ∧
      coxeterMatrixATilde2.geometricReflection 0 u 2 = u 2 := by
    have hsum : u = u 0 • Finsupp.single 0 1 + u 1 • Finsupp.single 1 1 +
        u 2 • Finsupp.single 2 1 := by ext x; rcases zmod3_eq_cases x with rfl | rfl | rfl <;>
      simp [hne.1, hne.1.symm, hne.2.1, hne.2.1.symm, hne.2.2, hne.2.2.symm]
    have hf (j : ZMod 3) (hj : (0 : ZMod 3) ≠ j) : coxeterMatrixATilde2.geometricForm
        (Finsupp.single 0 1) (Finsupp.single j 1) = -1 / 2 := by
      rw [coxeterMatrixATilde2.geometricForm_single_single, coxeterMatrixATilde2_off_diag hj]
      norm_num [Real.cos_pi_div_three]
    refine ⟨?_, coxeterMatrixATilde2.geometricReflection_apply_apply_of_ne hne.1.symm u,
      coxeterMatrixATilde2.geometricReflection_apply_apply_of_ne hne.2.1.symm u⟩
    have hform : coxeterMatrixATilde2.geometricForm (Finsupp.single 0 1) u =
        u 0 - u 1 / 2 - u 2 / 2 := by
      conv_lhs => rw [hsum]
      simp only [map_add, map_smul, smul_eq_mul,
        coxeterMatrixATilde2.geometricForm_single_self 0, hf 1 hne.1, hf 2 hne.2.1]
      ring
    rw [coxeterMatrixATilde2.geometricReflection_apply, hform]; simp; ring
  have hmap (ω : List (ZMod 3)) (v : ZMod 3 →₀ ℝ) :
      (cs.geometricRepresentation (cs.wordProd ω) v).mapDomain (· + 1) =
        cs.geometricRepresentation (cs.wordProd (ω.map (· + 1))) (v.mapDomain (· + 1)) := by
    induction ω with
    | nil => simp [cs.wordProd_nil]
    | cons a t ih =>
      simp only [cs.wordProd_cons, List.map_cons, map_mul, mul_apply_eq_comp,
        cs.geometricRepresentation_simple]
      rw [coxeterMatrixATilde2.mapDomain_geometricReflection (M' := coxeterMatrixATilde2)
        (fun _ _ ↦ by simp only [coxeterMatrixATilde2_apply, add_left_inj]), ih]
  let v (m : ℕ) : ZMod 3 →₀ ℝ := cs.geometricRepresentation
    (cs.wordProd (gammaWord 0 m)) (Finsupp.single (m : ZMod 3) 1)
  have hpos_vec (m : ℕ) : 1 ≤ v m 0 ∧ v m 2 ≤ v m 1 ∧ v m 1 ≤ v m 0 ∧ 0 ≤ v m 2 := by
    induction m with
    | zero =>
      simp [v, gammaWord_zero, cs.wordProd_nil, one_apply_eq_self, hne.1.symm, hne.2.1.symm]
    | succ k ih =>
      dsimp only [v] at ih ⊢
      rw [gammaWord_succ, cs.wordProd_cons, map_mul, mul_apply_eq_comp,
        cs.geometricRepresentation_simple, show gammaWord (0 + 1 : ZMod 3) k =
          (gammaWord 0 k).map (· + 1) by rw [map_add_gammaWord, zero_add],
        show ((k + 1 : ℕ) : ZMod 3) = (k : ZMod 3) + 1 by push_cast; ring,
        ← Finsupp.mapDomain_single (f := (· + 1)) (a := (k : ZMod 3)) (b := (1 : ℝ)), ← hmap]
      have hrefl := hgeom0 ((v k).mapDomain (· + 1))
      have heq (j : ZMod 3) : ((v k).mapDomain (· + 1)) (j + 1) = v k j :=
        Finsupp.mapDomain_apply_of_injective (add_left_injective (1 : ZMod 3)) _ j
      have h0' := heq 2; have h1' := heq 0; have h2' := heq 1
      simp only [zmod3_evals] at h0' h1' h2'
      rw [hrefl.1, hrefl.2.1, hrefl.2.2, h0', h1', h2']
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [CoxeterSystem.IsReduced, length_gammaWord]
  induction n with
  | zero => simp [cs.length_one]
  | succ k ih =>
    have hv := hpos_vec k; dsimp only [v] at hv
    have hvpos : 0 < v k := lt_of_le_of_ne (Finsupp.le_def.mpr fun j ↦ by
      rcases zmod3_eq_cases j with rfl | rfl | rfl <;>
        simp only [Finsupp.coe_zero, Pi.zero_apply] <;> linarith)
      (fun h0 ↦ by have h00 := congrArg (· 0) h0; simp at h00; linarith)
    rw [gammaWord_succ_right, cs.wordProd_append, cs.wordProd_singleton, zero_add,
      cs.not_isRightDescent_iff.mp ((cs.geometricRepresentation_single_pos_iff _ _).mp hvpos), ih]

private theorem isReduced_of_aut_gammaWord_zero {n : ℕ} {ω : List (ZMod 3)}
    (hlen : ω.length = n) (φ : W ≃* W) (f : ZMod 3 → ZMod 3)
    (hφ : ∀ l : List (ZMod 3), φ (cs.wordProd l) = cs.wordProd (l.map f))
    (heq : φ (cs.wordProd ω) = cs.wordProd (gammaWord 0 n)) : cs.IsReduced ω := by
  rw [CoxeterSystem.IsReduced, hlen]
  refine le_antisymm (by rw [← hlen]; exact cs.length_wordProd_le ω) ?_
  obtain ⟨ω', hred, hprod⟩ := cs.exists_isReduced (cs.wordProd ω)
  have h0 := (isReduced_gammaWord_zero n).eq; rw [length_gammaWord] at h0
  have h2 := cs.length_wordProd_le (ω'.map f)
  rw [← hφ, ← hprod, heq, h0, List.length_map, ← hred.eq, ← hprod] at h2; exact h2

/-- Every increasing word `γᵢ(n)` is reduced in `Ã₂`. -/
theorem isReduced_gammaWord (i : ZMod 3) (n : ℕ) : cs.IsReduced (gammaWord i n) :=
  isReduced_of_aut_gammaWord_zero (length_gammaWord i n) (shiftAut (-i)) (· + (-i))
    (shiftAut_wordProd (-i)) (by rw [shiftAut_wordProd, map_add_gammaWord, add_neg_cancel])

/-- Every decreasing word `δⱼ(n)` is reduced in `Ã₂`. -/
theorem isReduced_deltaWord (i : ZMod 3) (n : ℕ) : cs.IsReduced (deltaWord i n) := by
  have hswap : ∀ m a, (gammaWord a m).map (-·) = deltaWord (-a) m := fun m ↦ by
    induction m with | zero => intro _; simp | succ k ih =>
      intro a; rw [gammaWord_succ, List.map_cons, deltaWord_succ, ih, neg_add, ← sub_eq_add_neg]
  have hsp (ω : List (ZMod 3)) : swap12Aut (cs.wordProd ω) = cs.wordProd (ω.map (-·)) := by
    induction ω with
    | nil => simp [cs.wordProd_nil]
    | cons a t ih => simp [cs.wordProd_cons, ← s_def, ih]
  refine isReduced_of_aut_gammaWord_zero (length_deltaWord i n)
    ((shiftAut (-i)).trans swap12Aut) (fun x ↦ -(x + (-i)))
    (fun l ↦ by simp [shiftAut_wordProd, hsp, List.map_map, Function.comp_def]) ?_
  have hswap0 : (gammaWord 0 n).map (-·) = deltaWord 0 n := by simpa using hswap n 0
  simp [MulEquiv.trans_apply, shiftAut_wordProd, map_add_deltaWord, hsp, ← hswap0, List.map_map]

/-! ### Parity indicator `ε_k` and tunnels -/

/-- The parity indicator `ε_k`, equal to `0` if `k` is even and `1` if `k` is odd. -/
def epsParity (k : ℤ) : ℤ := if Even k then 0 else 1
theorem epsParity_def (k : ℤ) : epsParity k = if Even k then 0 else 1 := by rfl
@[simp] theorem epsParity_zero : epsParity 0 = 0 := by simp [epsParity_def]
@[simp] theorem epsParity_one : epsParity 1 = 1 := by simp [epsParity_def]
@[simp] theorem epsParity_neg_one : epsParity (-1) = 1 := by simp [epsParity_def]
theorem epsParity_two_mul (k : ℤ) : epsParity (2 * k) = 0 := by simp [epsParity_def]
theorem epsParity_two_mul_add_one (k : ℤ) : epsParity (2 * k + 1) = 1 := by
  simp [epsParity_def, Int.not_even_iff_odd.mpr ⟨k, rfl⟩]
theorem epsParity_add_two_mul (m k : ℤ) : epsParity (m + 2 * k) = epsParity m := by
  simp [epsParity_def, Int.even_add, even_two]
theorem epsParity_add_neg_sub_one (m : ℤ) : epsParity m + epsParity (-m - 1) = 1 := by
  by_cases hm : Even m <;> simp [epsParity_def, hm, show -m - 1 = -(m + 1) by ring,
    Int.even_add, show ¬Even (1 : ℤ) by decide]
theorem epsParity_zero_or_one (k : ℤ) : epsParity k = 0 ∨ epsParity k = 1 := by
  by_cases hk : Even k <;> simp [epsParity_def, hk]
theorem even_add_epsParity (k : ℤ) : Even (k + epsParity k) :=
  (Int.even_or_odd k).elim (fun h ↦ by simp [epsParity_def, h]) fun ⟨m, h⟩ ↦
    h ▸ ⟨m + 1, by rw [epsParity_two_mul_add_one]; ring⟩
theorem even_sub_epsParity (k : ℤ) : Even (k - epsParity k) :=
  (Int.even_or_odd k).elim (fun h ↦ by simp [epsParity_def, h]) fun ⟨m, h⟩ ↦
    h ▸ ⟨m, by rw [epsParity_two_mul_add_one]; ring⟩
private theorem epsParity_add_pm_one (m d : ℤ) (hd : d = 1 ∨ d = -1) :
    epsParity (m + d) = 1 - epsParity m := by
  by_cases hm : Even m <;> rcases hd with rfl | rfl <;>
    simp [epsParity_def, hm, Int.even_add, show ¬Even (-1 : ℤ) by decide]

/-- The `n`-th `γ`-tunnel `{w | n < ⟨barycenter w, γ⟩ < n + 1}`. -/
def gammaTunnel (γ : E) (n : ℤ) : Set W :=
  {w | (n : ℝ) < inner ℝ (barycenter w) γ ∧ inner ℝ (barycenter w) γ < (n + 1 : ℝ)}
theorem gammaTunnel_def (γ : E) (n : ℤ) : gammaTunnel γ n =
    {w | (n : ℝ) < inner ℝ (barycenter w) γ ∧ inner ℝ (barycenter w) γ < (n + 1 : ℝ)} := by rfl
@[simp] theorem mem_gammaTunnel_iff {γ : E} {n : ℤ} {w : W} : w ∈ gammaTunnel γ n ↔
    (n : ℝ) < inner ℝ (barycenter w) γ ∧ inner ℝ (barycenter w) γ < (n + 1 : ℝ) := by rfl

/-- Two alcoves `u, v ∈ W` lie in the same `γ`-tunnel if they share `gammaTunnel γ n`. -/
def sameTunnel (γ : E) (u v : W) : Prop :=
  ∃ n : ℤ, u ∈ gammaTunnel γ n ∧ v ∈ gammaTunnel γ n
theorem sameTunnel_def (γ : E) (u v : W) :
    sameTunnel γ u v ↔ ∃ n : ℤ, u ∈ gammaTunnel γ n ∧ v ∈ gammaTunnel γ n := by rfl
theorem sameTunnel_symm {γ : E} {u v : W} (h : sameTunnel γ u v) : sameTunnel γ v u :=
  let ⟨n, hu, hv⟩ := h; ⟨n, hv, hu⟩
theorem sameTunnel_trans {γ : E} {u v w : W} (h1 : sameTunnel γ u v) (h2 : sameTunnel γ v w) :
    sameTunnel γ u w := by
  rcases h1 with ⟨n1, hu, hv1⟩; rcases h2 with ⟨n2, hv2, hw⟩
  have h12 : n1 < n2 + 1 := by exact_mod_cast (hv1.1.trans hv2.2 : (n1 : ℝ) < n2 + 1)
  have h21 : n2 < n1 + 1 := by exact_mod_cast (hv2.1.trans hv1.2 : (n2 : ℝ) < n1 + 1)
  exact ⟨n1, hu, (by omega : n1 = n2) ▸ hw⟩

/-! ### Coordinate words, regions, and the parity involution -/

/-- Repaired even-coordinate word `(n, m) ∈ ℤ × ℤ` (fixing `Shadows.tex:461,463`). -/
def coordEvenWord (n m : ℤ) : List (ZMod 3) :=
  if 0 ≤ n then if 0 ≤ m then gammaWord 0 n.toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat
    else gammaWord 0 n.toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat
  else if 0 ≤ m then deltaWord 2 (-n).toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat
    else deltaWord 2 (-n).toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat
theorem coordEvenWord_def (n m : ℤ) : coordEvenWord n m =
    if 0 ≤ n then if 0 ≤ m then gammaWord 0 n.toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat
      else gammaWord 0 n.toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat
    else if 0 ≤ m then deltaWord 2 (-n).toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat
      else deltaWord 2 (-n).toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat := by rfl
theorem coordEvenWord_nonneg_nonneg {n m : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) :
    coordEvenWord n m = gammaWord 0 n.toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat := by
  simp [coordEvenWord_def, hn, hm]
theorem coordEvenWord_neg_nonneg {n m : ℤ} (hn : n < 0) (hm : 0 ≤ m) : coordEvenWord n m =
    deltaWord 2 (-n).toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat := by
  simp [coordEvenWord_def, not_le.mpr hn, hm]
theorem coordEvenWord_nonneg_neg {n m : ℤ} (hn : 0 ≤ n) (hm : m < 0) : coordEvenWord n m =
    gammaWord 0 n.toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat := by
  simp [coordEvenWord_def, hn, not_le.mpr hm]
theorem coordEvenWord_neg_neg {n m : ℤ} (hn : n < 0) (hm : m < 0) : coordEvenWord n m =
    deltaWord 2 (-n).toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat := by
  simp [coordEvenWord_def, not_le.mpr hn, not_le.mpr hm]

/-- The group element `coordEven n m ∈ Ã₂`. -/
noncomputable def coordEven (n m : ℤ) : W := cs.wordProd (coordEvenWord n m)
theorem coordEven_def (n m : ℤ) : coordEven n m = cs.wordProd (coordEvenWord n m) := by rfl
@[simp] theorem coordEven_zero_zero : coordEven 0 0 = 1 := by
  simp [coordEven_def, coordEvenWord_def, cs.wordProd_nil]

/-- Independent odd-coordinate tunnel word `(n, m) ∈ ℤ × ℤ` (`Shadows.tex:486-503`): `n` steps
in the `β`-tunnel followed by `m` steps in the `α`-tunnel. -/
def coordOddWord (n m : ℤ) : List (ZMod 3) :=
  if 0 ≤ n then if 0 ≤ m then gammaWord 0 n.toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat
    else gammaWord 0 n.toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat
  else if 0 ≤ m then deltaWord 2 (-n).toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat
    else deltaWord 2 (-n).toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat
theorem coordOddWord_def (n m : ℤ) : coordOddWord n m =
    if 0 ≤ n then if 0 ≤ m then gammaWord 0 n.toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat
      else gammaWord 0 n.toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat
    else if 0 ≤ m then deltaWord 2 (-n).toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat
      else deltaWord 2 (-n).toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat := by rfl
theorem coordOddWord_nonneg_nonneg {n m : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) :
    coordOddWord n m = gammaWord 0 n.toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat := by
  simp [coordOddWord_def, hn, hm]
theorem coordOddWord_neg_nonneg {n m : ℤ} (hn : n < 0) (hm : 0 ≤ m) : coordOddWord n m =
    deltaWord 2 (-n).toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat := by
  simp [coordOddWord_def, not_le.mpr hn, hm]
theorem coordOddWord_nonneg_neg {n m : ℤ} (hn : 0 ≤ n) (hm : m < 0) : coordOddWord n m =
    gammaWord 0 n.toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat := by
  simp [coordOddWord_def, hn, not_le.mpr hm]
theorem coordOddWord_neg_neg {n m : ℤ} (hn : n < 0) (hm : m < 0) : coordOddWord n m =
    deltaWord 2 (-n).toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat := by
  simp [coordOddWord_def, not_le.mpr hn, not_le.mpr hm]

/-- The group element `coordOdd n m ∈ Ã₂` defined by the odd-`n` tunnel gallery. -/
noncomputable def coordOdd (n m : ℤ) : W := cs.wordProd (coordOddWord n m)
theorem coordOdd_def (n m : ℤ) : coordOdd n m = cs.wordProd (coordOddWord n m) := by rfl

/-- The `s₀`-region `{(n, m) | n > 0 ∧ -n ≤ m}` (`Shadows.tex:478`). -/
def regionS0 : Set (ℤ × ℤ) := {p | 0 < p.1 ∧ -p.1 ≤ p.2}
/-- The `s₁`-region `{(n, m) | n ≤ 0 ∧ m > 0}` (`Shadows.tex:479`). -/
def regionS1 : Set (ℤ × ℤ) := {p | p.1 ≤ 0 ∧ 0 < p.2}
/-- The `s₂`-region (`Shadows.tex:480`). -/
def regionS2 : Set (ℤ × ℤ) :=
  {p | (p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ p ≠ (0, 0)) ∨ (0 < p.1 ∧ p.2 < -p.1)}
theorem mem_regionS0_iff {p : ℤ × ℤ} : p ∈ regionS0 ↔ 0 < p.1 ∧ -p.1 ≤ p.2 := by rfl
theorem mem_regionS1_iff {p : ℤ × ℤ} : p ∈ regionS1 ↔ p.1 ≤ 0 ∧ 0 < p.2 := by rfl
theorem mem_regionS2_iff {p : ℤ × ℤ} :
    p ∈ regionS2 ↔ (p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ p ≠ (0, 0)) ∨ (0 < p.1 ∧ p.2 < -p.1) := by rfl
theorem disjoint_regionS0_regionS1 : Disjoint regionS0 regionS1 :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ absurd h0.1 (not_lt.mpr h1.1)
theorem disjoint_regionS0_regionS2 : Disjoint regionS0 regionS2 :=
  Set.disjoint_left.mpr fun _ ⟨h01, h02⟩ ↦ by rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> omega
theorem disjoint_regionS1_regionS2 : Disjoint regionS1 regionS2 :=
  Set.disjoint_left.mpr fun _ ⟨h11, h12⟩ ↦ by rintro (⟨_, h2, _⟩ | ⟨h0, _⟩) <;> omega
theorem zero_notMem_regionS0 : (0, 0) ∉ regionS0 := by simp [mem_regionS0_iff]
theorem zero_notMem_regionS1 : (0, 0) ∉ regionS1 := by simp [mem_regionS1_iff]
theorem zero_notMem_regionS2 : (0, 0) ∉ regionS2 := by simp [mem_regionS2_iff]
theorem regionS0_union_regionS1_union_regionS2 :
    regionS0 ∪ regionS1 ∪ regionS2 = ({(0, 0)} : Set (ℤ × ℤ))ᶜ := by
  ext ⟨n, m⟩; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff,
    mem_regionS0_iff, mem_regionS1_iff, mem_regionS2_iff, ne_eq, Prod.mk.injEq]; omega

/-- The parity-swapping coordinate involution (`Shadows.tex:516`). -/
def coordInv (n m : ℤ) : ℤ × ℤ := (n + m + 1 - epsParity m, -m - 1)
theorem coordInv_def (n m : ℤ) : coordInv n m = (n + m + 1 - epsParity m, -m - 1) := by rfl
@[simp] theorem coordInv_fst (n m : ℤ) : (coordInv n m).1 = n + m + 1 - epsParity m := by rfl
@[simp] theorem coordInv_snd (n m : ℤ) : (coordInv n m).2 = -m - 1 := by rfl
theorem coordInv_involutive (n m : ℤ) : coordInv (coordInv n m).1 (coordInv n m).2 = (n, m) := by
  have := epsParity_add_neg_sub_one m; ext <;> simp only [coordInv_fst, coordInv_snd] <;> linarith
theorem even_coordInv_fst_iff (n m : ℤ) : Even (coordInv n m).1 ↔ ¬Even n := by
  obtain ⟨k, _⟩ := even_sub_epsParity m
  rw [coordInv_fst, show n + m + 1 - epsParity m = n + (2 * k + 1) by linarith, Int.even_add]
  simp [Int.not_even_iff_odd.mpr ⟨k, rfl⟩]
theorem coordInv_second_nonneg_iff (n m : ℤ) : 0 ≤ (coordInv n m).2 ↔ m < 0 := by
  rw [coordInv_snd]; omega
theorem even_coordInv_snd_iff (n m : ℤ) : Even (coordInv n m).2 ↔ ¬Even m := by
  rw [coordInv_snd, show -m - 1 = (-m) + (-1) by ring, Int.even_add]
  simp [show ¬Even (-1 : ℤ) by decide]

/-- The unified coordinate map `(n, m) ↦ coord n m ∈ Ã₂` (`Shadows.tex:558`). -/
noncomputable def coord (n m : ℤ) : W :=
  if Even n then coordEven n m else coordOdd n m
theorem coord_def (n m : ℤ) :
    coord n m = if Even n then coordEven n m else coordOdd n m := by rfl
@[simp] theorem coord_of_even {n : ℤ} (hn : Even n) (m : ℤ) : coord n m = coordEven n m := by
  simp [coord_def, hn]
theorem coord_of_odd_eq_coordOdd {n : ℤ} (hn : Odd n) (m : ℤ) : coord n m = coordOdd n m := by
  simp [coord_def, Int.not_even_iff_odd.mpr hn]
theorem coord_zero_zero : coord 0 0 = 1 := by simp

/-! ### Euclidean action, barycenter formulas, and right-multiplication table -/

private noncomputable abbrev coords3 (x : E) : ℝ × ℝ × ℝ := (x.1.ofLp 0, x.1.ofLp 1, x.1.ofLp 2)
private def affineStep (k : ZMod 3) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if k = 0 then (p.2.2 + 1, p.2.1, p.1 - 1) else if k = 1 then (p.1, p.2.2, p.2.1)
  else (p.2.1, p.1, p.2.2)
private theorem affineStep_eval (p : ℝ × ℝ × ℝ) : affineStep 0 p = (p.2.2 + 1, p.2.1, p.1 - 1) ∧
    affineStep 1 p = (p.1, p.2.2, p.2.1) ∧ affineStep 2 p = (p.2.1, p.1, p.2.2) := by
  simp [affineStep, zmod3_evals]

private theorem toAffineWeyl_wordProd_coords (ω : List (ZMod 3)) (x : E) :
    coords3 ((toAffineWeyl (cs.wordProd ω)).1 x) = ω.foldr affineStep (coords3 x) := by
  induction ω with
  | nil => simp [cs.wordProd_nil]
  | cons k t ih =>
    rw [cs.wordProd_cons, ← s_def, map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul,
      Function.comp_apply, List.foldr_cons, ← ih]
    rcases zmod3_eq_cases k with rfl | rfl | rfl <;> simp [coords3, affineStep_eval,
      toAffineWeyl_s0, toAffineWeyl_s1, toAffineWeyl_s2, affineRefl_rootAlphaBeta_coord,
      affineRefl_rootBeta_coord, affineRefl_rootAlpha_coord]

private theorem wordProd_eq_of_foldr {ω₁ ω₂ : List (ZMod 3)}
    (h : ∀ x₀ x₁ x₂ : ℝ, ω₁.foldr affineStep (x₀, x₁, x₂) = ω₂.foldr affineStep (x₀, x₁, x₂)) :
    cs.wordProd ω₁ = cs.wordProd ω₂ := by
  refine toAffineWeyl_injective (Subtype.ext (AffineEquiv.ext fun x ↦ ?_))
  have hq := (toAffineWeyl_wordProd_coords ω₁ x).trans
    ((h _ _ _).trans (toAffineWeyl_wordProd_coords ω₂ x).symm)
  exact E_ext (congrArg Prod.fst hq) (congrArg (·.2.1) hq) (congrArg (·.2.2) hq)

private theorem toAffineWeyl_shift_coords (ω : List (ZMod 3)) (v₀ v₁ v₂ : ℝ)
    (hv : ∀ x₀ x₁ x₂ : ℝ, ω.foldr affineStep (x₀, x₁, x₂) = (x₀ + v₀, x₁ + v₁, x₂ + v₂))
    (k : ℤ) (x : E) :
    ((toAffineWeyl ((cs.wordProd ω) ^ k)).1 x).1.ofLp 0 = x.1.ofLp 0 + (k : ℝ) * v₀ ∧
    ((toAffineWeyl ((cs.wordProd ω) ^ k)).1 x).1.ofLp 1 = x.1.ofLp 1 + (k : ℝ) * v₁ ∧
    ((toAffineWeyl ((cs.wordProd ω) ^ k)).1 x).1.ofLp 2 = x.1.ofLp 2 + (k : ℝ) * v₂ := by
  set g := cs.wordProd ω
  have hg (y : E) : ((toAffineWeyl g).1 y).1.ofLp 0 = y.1.ofLp 0 + v₀ ∧
      ((toAffineWeyl g).1 y).1.ofLp 1 = y.1.ofLp 1 + v₁ ∧
      ((toAffineWeyl g).1 y).1.ofLp 2 = y.1.ofLp 2 + v₂ :=
    let h := (toAffineWeyl_wordProd_coords ω y).trans (hv _ _ _)
    ⟨congrArg Prod.fst h, congrArg (·.2.1) h, congrArg (·.2.2) h⟩
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul,
      Function.comp_apply]
    have h1 := hg ((toAffineWeyl (g ^ (m : ℤ))).1 x); push_cast at ih ⊢
    exact ⟨by linear_combination h1.1 + ih.1, by linear_combination h1.2.1 + ih.2.1,
      by linear_combination h1.2.2 + ih.2.2⟩
  | pred m ih =>
    set y := (toAffineWeyl (g ^ (-(m : ℤ) - 1))).1 x
    have hy : (toAffineWeyl g).1 y = (toAffineWeyl (g ^ (-(m : ℤ)))).1 x := by
      change ((toAffineWeyl g).1 * (toAffineWeyl (g ^ (-(m : ℤ) - 1))).1) x = _
      rw [← Subgroup.coe_mul, ← map_mul, ← zpow_one_add,
        show (1 : ℤ) + (-(m : ℤ) - 1) = -m by ring]
    have h1 := hg y; rw [hy] at h1; push_cast at ih ⊢
    exact ⟨by linear_combination -h1.1 + ih.1, by linear_combination -h1.2.1 + ih.2.1,
      by linear_combination -h1.2.2 + ih.2.2⟩

private noncomputable def shiftD6 (a : ZMod 3) : W := cs.wordProd (deltaWord a 6)
private noncomputable def shiftG6 : W := cs.wordProd (gammaWord 0 6)
private noncomputable def shiftM6 : W := shiftD6 1
private noncomputable def shiftNM2 : W := coordEven 2 2

private theorem shift_foldr (x₀ x₁ x₂ : ℝ) :
    ((gammaWord 0 6).foldr affineStep (x₀, x₁, x₂) = (x₀ + 2, x₁ - 1, x₂ - 1)) ∧
    ((deltaWord 1 6).foldr affineStep (x₀, x₁, x₂) = (x₀ + 1, x₁ - 2, x₂ + 1)) ∧
    ((coordEvenWord 2 2).foldr affineStep (x₀, x₁, x₂) = (x₀ + 1, x₁ - 1, x₂)) := by
  simp only [coordEvenWord_def, int_evals, ↓reduceIte, gammaWord_succ, gammaWord_zero,
    deltaWord_succ, deltaWord_zero, zmod3_evals, List.cons_append, List.nil_append,
    List.foldr_cons, List.foldr_nil, affineStep_eval]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> ring

private theorem shifts_zpow_comm (p q : ℤ) :
    shiftNM2 ^ p * shiftM6 ^ q = shiftM6 ^ q * shiftNM2 ^ p := by
  refine Commute.zpow_zpow ?_ p q; dsimp [Commute, SemiconjBy]
  rw [shiftM6, shiftD6, shiftNM2, coordEven_def, ← cs.wordProd_append, ← cs.wordProd_append]
  refine wordProd_eq_of_foldr fun _ _ _ ↦ ?_
  simp only [List.foldr_append, (shift_foldr _ _ _).2.1, (shift_foldr _ _ _).2.2]; ext <;> ring

private theorem toAffineWeyl_shifts_mul (k q : ℤ) (w : W) (x : E) :
    let y := (toAffineWeyl w).1 x; let z := (toAffineWeyl (shiftNM2 ^ k * shiftM6 ^ q * w)).1 x
    z.1.ofLp 0 = y.1.ofLp 0 + k + q ∧ z.1.ofLp 1 = y.1.ofLp 1 - k - 2 * q ∧
      z.1.ofLp 2 = y.1.ofLp 2 + q := by
  intro y
  have h1 := toAffineWeyl_shift_coords (deltaWord 1 6) 1 (-2) 1
    (fun _ _ _ ↦ (shift_foldr _ _ _).2.1) q y
  have h2 := toAffineWeyl_shift_coords (coordEvenWord 2 2) 1 (-1) 0
    (fun _ _ _ ↦ by rw [(shift_foldr _ _ _).2.2]; ext <;> ring) k
    ((toAffineWeyl (shiftM6 ^ q)).1 y)
  rw [← shiftD6, ← shiftM6] at h1; rw [← coordEven_def, ← shiftNM2] at h2
  simp only [mul_assoc, map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply]
  rw [h2.1, h2.2.1, h2.2.2, h1.1, h1.2.1, h1.2.2]; exact ⟨by ring, by ring, by ring⟩

private theorem shift_zpow_of_add_six {f : ℤ → W} {g : W}
    (hf : ∀ x : ℤ, f (x + 6) = g * f x) (q r : ℤ) : f (6 * q + r) = g ^ q * f r := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show 6 * ((k : ℤ) + 1) + r = (6 * k + r) + 6 by ring, hf, ih, add_comm (k : ℤ) 1,
      zpow_add, zpow_one, mul_assoc]
  | pred k ih =>
    have h := hf (6 * (-k - 1) + r)
    rw [show 6 * (-(k : ℤ) - 1) + r + 6 = 6 * (-k) + r by ring, ih] at h
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, mul_assoc,
      show (-1 : ℤ) + -(k : ℤ) = -k - 1 by ring, h, inv_mul_cancel_left]

private theorem semiconj_zpow {a x y : W} (h : a * x = y * a) (q : ℤ) :
    a * x ^ q = y ^ q * a := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← zpow_add_one]
  | pred k ih =>
    have hinv : a * x⁻¹ = y⁻¹ * a := by
      calc a * x⁻¹ = y⁻¹ * (y * a) * x⁻¹ := by rw [inv_mul_cancel_left]
        _ = y⁻¹ * (a * x) * x⁻¹ := by rw [← h]
        _ = y⁻¹ * a := by simp only [mul_assoc, mul_inv_cancel, mul_one]
    rw [zpow_sub_one, ← mul_assoc, ih, mul_assoc, hinv, ← mul_assoc, ← zpow_sub_one]

private noncomputable def prefixEven (n : ℤ) : W :=
  cs.wordProd (if 0 ≤ n then gammaWord 0 n.toNat else deltaWord 2 (-n).toNat)
private noncomputable def suffixEven (a : ZMod 3) (m : ℤ) : W :=
  cs.wordProd (if 0 ≤ m then deltaWord a m.toNat else gammaWord (a + 1) (-m).toNat)

private theorem shiftG6_mul_delta6 : shiftG6 * cs.wordProd (deltaWord 2 6) = 1 := by
  rw [shiftG6, ← cs.wordProd_append, ← cs.wordProd_nil]
  refine wordProd_eq_of_foldr fun _ _ _ ↦ by
    simp only [List.foldr_append, List.foldr_nil, (shift_foldr _ _ _).1, deltaWord_succ,
      deltaWord_zero, zmod3_evals, List.foldr_cons, affineStep_eval]; ext <;> ring

private theorem prefixEven_add_six (n : ℤ) : prefixEven (n + 6) = shiftG6 * prefixEven n := by
  have h6 : ((-6 + 6 : ℤ) = 0) ∧ ((-5 + 6 : ℤ) = 1) ∧ ((-4 + 6 : ℤ) = 2) ∧
      ((-3 + 6 : ℤ) = 3) ∧ ((-2 + 6 : ℤ) = 4) ∧ ((-1 + 6 : ℤ) = 5) := by decide
  by_cases hn0 : 0 ≤ n
  · simp only [prefixEven, hn0, show 0 ≤ n + 6 by omega, ↓reduceIte,
      show (n + 6).toNat = 6 + n.toNat by omega, gammaWord_add, cs.wordProd_append,
      show (0 : ZMod 3) + ((6 : ℕ) : ZMod 3) = 0 by decide]; rfl
  · by_cases hn6 : n < -6
    · simp only [prefixEven, hn0, show ¬0 ≤ n + 6 by omega, ↓reduceIte,
        show (-n).toNat = 6 + (-(n + 6)).toNat by omega, deltaWord_add, cs.wordProd_append,
        show (2 : ZMod 3) - ((6 : ℕ) : ZMod 3) = 2 by decide, ← mul_assoc,
        shiftG6_mul_delta6, one_mul]
    · interval_cases n <;>
        { simp only [prefixEven, shiftG6, h6, int_evals, ↓reduceIte, ← cs.wordProd_append]
          refine wordProd_eq_of_foldr fun _ _ _ ↦ by
            simp only [List.foldr_append, gammaWord_zero, gammaWord_succ, deltaWord_zero,
              deltaWord_succ, zmod3_evals, List.foldr_cons, List.foldr_nil, affineStep_eval,
              add_sub_cancel_right, sub_add_cancel] }

private theorem swap12Aut_wordProd (ω : List (ZMod 3)) :
    swap12Aut (cs.wordProd ω) = cs.wordProd (ω.map (-·)) := by
  induction ω with
  | nil => simp [cs.wordProd_nil]
  | cons a t ih => simp [cs.wordProd_cons, ← s_def, ih]

private theorem map_neg_gammaWord (a : ZMod 3) (n : ℕ) :
    (gammaWord a n).map (-·) = deltaWord (-a) n := by
  induction n generalizing a with
  | zero => simp
  | succ k ih => rw [gammaWord_succ, List.map_cons, deltaWord_succ, ih, neg_add, sub_eq_add_neg]

private theorem map_neg_deltaWord (a : ZMod 3) (n : ℕ) :
    (deltaWord a n).map (-·) = gammaWord (-a) n := by
  induction n generalizing a with
  | zero => simp
  | succ k ih =>
    rw [deltaWord_succ, List.map_cons, gammaWord_succ, ih, neg_sub, sub_eq_add_neg, add_comm]

private theorem shiftD6_mul_gamma6 (a : ZMod 3) :
    shiftD6 a * cs.wordProd (gammaWord (a + 1) 6) = 1 := by
  have hs := congrArg (fun w ↦ shiftAut a (swap12Aut w)) shiftG6_mul_delta6
  have ha : -(2 : ZMod 3) + a = a + 1 := by
    rw [show (-2 : ZMod 3) = 1 by decide]; ring
  rw [map_mul, map_mul, map_one, map_one, shiftG6, swap12Aut_wordProd, map_neg_gammaWord,
    neg_zero, shiftAut_wordProd, map_add_deltaWord, zero_add, swap12Aut_wordProd,
    map_neg_deltaWord, shiftAut_wordProd, map_add_gammaWord, ha] at hs
  exact hs

private theorem suffixEven_add_six (a : ZMod 3) (m : ℤ) :
    suffixEven a (m + 6) = shiftD6 a * suffixEven a m := by
  have heq (x : ℤ) : suffixEven a x = shiftAut a (swap12Aut (prefixEven x)) := by
    simp only [suffixEven, prefixEven, swap12Aut_wordProd, shiftAut_wordProd]; congr 1; split_ifs
    · rw [map_neg_gammaWord, neg_zero, map_add_deltaWord, zero_add]
    · rw [map_neg_deltaWord, map_add_gammaWord,
        show -(2 : ZMod 3) + a = a + 1 by
          rw [show (-2 : ZMod 3) = 1 by decide]; ring]
  have hd : shiftD6 a = shiftAut a (swap12Aut shiftG6) := by
    rw [shiftD6, shiftG6, swap12Aut_wordProd, map_neg_gammaWord, neg_zero, shiftAut_wordProd,
      map_add_deltaWord, zero_add]
  rw [heq (m + 6), heq m, hd, ← map_mul, ← map_mul, prefixEven_add_six]

private theorem int_mod6_evals :
    ((0 - 0 : ℤ) % 6 = 0) ∧ ((1 - 0 : ℤ) % 6 = 1) ∧ ((2 - 0 : ℤ) % 6 = 2) ∧
    ((3 - 0 : ℤ) % 6 = 3) ∧ ((4 - 0 : ℤ) % 6 = 4) ∧ ((5 - 0 : ℤ) % 6 = 5) ∧
    ((0 - 2 : ℤ) % 6 = 4) ∧ ((1 - 2 : ℤ) % 6 = 5) ∧ ((2 - 2 : ℤ) % 6 = 0) ∧
    ((3 - 2 : ℤ) % 6 = 1) ∧ ((4 - 2 : ℤ) % 6 = 2) ∧ ((5 - 2 : ℤ) % 6 = 3) ∧
    ((0 - 4 : ℤ) % 6 = 2) ∧ ((1 - 4 : ℤ) % 6 = 3) ∧ ((2 - 4 : ℤ) % 6 = 4) ∧
    ((3 - 4 : ℤ) % 6 = 5) ∧ ((4 - 4 : ℤ) % 6 = 0) ∧ ((5 - 4 : ℤ) % 6 = 1) ∧
    ((0 - 0 : ℤ) / 6 = 0) ∧ ((1 - 0 : ℤ) / 6 = 0) ∧ ((2 - 0 : ℤ) / 6 = 0) ∧
    ((3 - 0 : ℤ) / 6 = 0) ∧ ((4 - 0 : ℤ) / 6 = 0) ∧ ((5 - 0 : ℤ) / 6 = 0) ∧
    ((0 - 2 : ℤ) / 6 = -1) ∧ ((1 - 2 : ℤ) / 6 = -1) ∧ ((2 - 2 : ℤ) / 6 = 0) ∧
    ((3 - 2 : ℤ) / 6 = 0) ∧ ((4 - 2 : ℤ) / 6 = 0) ∧ ((5 - 2 : ℤ) / 6 = 0) ∧
    ((0 - 4 : ℤ) / 6 = -1) ∧ ((1 - 4 : ℤ) / 6 = -1) ∧ ((2 - 4 : ℤ) / 6 = -1) ∧
    ((3 - 4 : ℤ) / 6 = -1) ∧ ((4 - 4 : ℤ) / 6 = 0) ∧ ((5 - 4 : ℤ) / 6 = 0) ∧
    ((0 : ℤ) / 2 = 0) ∧ ((2 : ℤ) / 2 = 1) ∧ ((4 : ℤ) / 2 = 2) := by decide

private theorem coordEven_eq_zpow_shift_mul {n : ℤ} (hn : Even n) (m : ℤ) :
    coordEven n m = shiftNM2 ^ (n / 2) * shiftM6 ^ ((m - n) / 6) * coordEven 0 ((m - n) % 6) := by
  have hcw (a b : ℤ) : coordEven a b = prefixEven a * suffixEven ((a : ZMod 3) + 1) b := by
    rw [coordEven_def, prefixEven, suffixEven, ← cs.wordProd_append]; congr 1
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;>
      simp [coordEvenWord_def, ha, hb, add_assoc, one_add_one_eq_two]
  set rn := n % 6; set rm := m % 6; set qn := n / 6; set qm := m / 6
  have hrn : rn = 0 ∨ rn = 2 ∨ rn = 4 := by obtain ⟨k, rfl⟩ := hn; omega
  have hrm0 : 0 ≤ rm := Int.emod_nonneg _ (by decide)
  have hrm6 : rm < 6 := Int.emod_lt_of_pos _ (by decide)
  have hnz : (n : ZMod 3) = (rn : ZMod 3) := by
    rw [show n = 6 * qn + rn by omega]; push_cast
    rw [show (6 : ZMod 3) = 0 by decide, zero_mul, zero_add]
  have hconj : prefixEven rn * shiftD6 ((rn : ZMod 3) + 1) = shiftM6 * prefixEven rn := by
    rcases hrn with hr | hr | hr <;> rw [hr]
    · simp [prefixEven, shiftD6, shiftM6, gammaWord_zero, cs.wordProd_nil]
    all_goals
      { simp only [prefixEven, shiftD6, shiftM6, int_evals, zmod3_evals, ↓reduceIte,
          ← cs.wordProd_append]
        refine wordProd_eq_of_foldr fun _ _ _ ↦ by
          simp only [List.foldr_append, gammaWord_zero, gammaWord_succ, deltaWord_zero,
            deltaWord_succ, zmod3_evals, List.foldr_cons, List.foldr_nil, affineStep_eval]
          ext <;> ring }
  have hG6_rel : shiftG6 ^ qn * shiftM6 ^ qm = shiftNM2 ^ (3 * qn) * shiftM6 ^ (qm - qn) := by
    have hmul : shiftG6 * shiftM6 = shiftNM2 ^ (3 : ℕ) := by
      rw [pow_three, shiftG6, shiftM6, shiftD6, shiftNM2, coordEven_def,
        ← cs.wordProd_append, ← cs.wordProd_append, ← cs.wordProd_append]
      refine wordProd_eq_of_foldr fun _ _ _ ↦ by
        simp only [List.foldr_append, (shift_foldr _ _ _).1, (shift_foldr _ _ _).2.1,
          (shift_foldr _ _ _).2.2]; ext <;> ring
    have hcomm : Commute (shiftNM2 ^ (3 : ℤ)) shiftM6⁻¹ := by
      simpa [Commute, SemiconjBy] using shifts_zpow_comm 3 (-1)
    rw [show shiftG6 = shiftNM2 ^ (3 : ℤ) * shiftM6⁻¹ by
        rw [zpow_ofNat]; exact eq_mul_inv_of_mul_eq hmul,
      hcomm.mul_zpow, ← zpow_mul, inv_zpow, ← zpow_neg, mul_assoc, ← zpow_add,
      show -qn + qm = qm - qn by ring]
  have hbase : coordEven rn rm =
      shiftNM2 ^ (rn / 2) * shiftM6 ^ ((rm - rn) / 6) * coordEven 0 ((rm - rn) % 6) := by
    have hM_w : ∀ q : ℤ, q = 0 ∨ q = -1 →
        shiftM6 ^ q = cs.wordProd (if q = 0 then [] else gammaWord 2 6) := by
      rintro q (rfl | rfl); · simp [cs.wordProd_nil]
      simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, zpow_neg_one]
      exact (eq_inv_of_mul_eq_one_right <| by
        simpa [shiftM6, zmod3_evals] using shiftD6_mul_gamma6 1).symm
    have hNM_w : ∀ k : ℤ, k = 0 ∨ k = 1 ∨ k = 2 → shiftNM2 ^ k = cs.wordProd (if k = 0 then []
        else if k = 1 then coordEvenWord 2 2 else coordEvenWord 2 2 ++ coordEvenWord 2 2) := by
      rintro k (rfl | rfl | rfl); · simp [cs.wordProd_nil]
      · simp [shiftNM2, coordEven_def]
      · rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq, shiftNM2, coordEven_def]
        simp [cs.wordProd_append]
    have hite : ((1 : ℤ) ≠ 0) ∧ ((2 : ℤ) ≠ 0) ∧ ((2 : ℤ) ≠ 1) ∧ ((-1 : ℤ) ≠ 0) := by decide
    rcases hrn with hr | hr | hr <;> rw [hr] <;> interval_cases rm <;>
      simp only [int_mod6_evals, coordEven_def] <;>
      { rw [hNM_w _ (by decide), hM_w _ (by decide), ← cs.wordProd_append, ← cs.wordProd_append]
        refine wordProd_eq_of_foldr fun _ _ _ ↦ by
          simp only [hite, List.foldr_append, coordEvenWord_def, int_evals, zmod3_evals,
            ↓reduceIte, gammaWord_zero, gammaWord_succ, deltaWord_zero, deltaWord_succ,
            List.foldr_cons, List.foldr_nil, affineStep_eval,
            add_sub_cancel_right, sub_add_cancel] }
  rw [hcw n m, hnz, show n = 6 * qn + rn by omega, show m = 6 * qm + rm by omega,
    shift_zpow_of_add_six prefixEven_add_six,
    shift_zpow_of_add_six (suffixEven_add_six ((rn : ZMod 3) + 1)), mul_assoc (shiftG6 ^ qn),
    ← mul_assoc (prefixEven rn), semiconj_zpow hconj qm, ← mul_assoc (shiftG6 ^ qn),
    ← mul_assoc (shiftG6 ^ qn), hG6_rel, mul_assoc (shiftNM2 ^ _ * _), ← hcw rn rm, hbase,
    show (6 * qm + rm - (6 * qn + rn)) % 6 = (rm - rn) % 6 by omega,
    show (6 * qn + rn) / 2 = 3 * qn + rn / 2 by omega,
    show (6 * qm + rm - (6 * qn + rn)) / 6 = (qm - qn) + (rm - rn) / 6 by omega,
    zpow_add, zpow_add]
  simp only [← mul_assoc]
  rw [mul_assoc (shiftNM2 ^ (3 * qn)), ← shifts_zpow_comm (rn / 2) (qm - qn), ← mul_assoc]

/-- Exact Euclidean coordinates of `barycenter (coordEven n m)` for even `n`:
`6 x₀ = 2n + m + 2 - ε_m`, `6 x₁ = -(n + 2m)`, `6 x₂ = -n + m - 2 + ε_m`. -/
theorem barycenter_coordEven_coords {n : ℤ} (hn : Even n) (m : ℤ) :
    6 * (barycenter (coordEven n m)).1.ofLp 0 = 2 * (n : ℝ) + m + 2 - epsParity m ∧
    6 * (barycenter (coordEven n m)).1.ofLp 1 = -((n : ℝ) + 2 * m) ∧
    6 * (barycenter (coordEven n m)).1.ofLp 2 = -(n : ℝ) + m - 2 + epsParity m := by
  set k := n / 2; set q := (m - n) / 6; set r := (m - n) % 6
  have hn2 : n = 2 * k := by obtain ⟨t, rfl⟩ := hn; omega
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
  have hr6 : r < 6 := Int.emod_lt_of_pos _ (by decide)
  have heps : epsParity m = epsParity r := by
    rw [show m = r + 2 * (3 * q + k) by omega, epsParity_add_two_mul]
  have hs := toAffineWeyl_shifts_mul k q (coordEven 0 r) barycenter0
  rw [coordEven_eq_zpow_shift_mul hn m, barycenter_def]; change _ = _ ∧ _ = _ ∧ _ = _ at hs
  have hcw : coordEven 0 r = cs.wordProd (deltaWord 1 r.toNat) := by
    rw [coordEven_def, coordEvenWord_nonneg_nonneg le_rfl hr0]; simp
  have hc := toAffineWeyl_wordProd_coords (deltaWord 1 r.toNat) barycenter0; rw [← hcw] at hc
  have h0 := (congrArg Prod.fst hc).symm; have h1 := (congrArg (·.2.1) hc).symm
  have h2 := (congrArg (·.2.2) hc).symm; have hb0 := barycenter0_coords
  have hr_coords :
      6 * ((toAffineWeyl (coordEven 0 r)).1 barycenter0).1.ofLp 0 = (r : ℝ) + 2 - epsParity r ∧
      6 * ((toAffineWeyl (coordEven 0 r)).1 barycenter0).1.ofLp 1 = -2 * (r : ℝ) ∧
      6 * ((toAffineWeyl (coordEven 0 r)).1 barycenter0).1.ofLp 2 = (r : ℝ) - 2 + epsParity r := by
    interval_cases r <;>
      { simp only [int_evals, deltaWord_zero, deltaWord_succ, zmod3_evals, List.foldr_cons,
          List.foldr_nil, affineStep_eval] at h0 h1 h2
        simp only [epsParity_def, Int.even_iff]; rw [← h0, ← h1, ← h2]
        norm_num [hb0.1, hb0.2.1, hb0.2.2] }
  have : (n : ℝ) = 2 * k := by exact_mod_cast hn2
  have : (m : ℝ) = n + 6 * q + r := by exact_mod_cast (by omega : m = n + 6 * q + r)
  have : (epsParity m : ℝ) = epsParity r := by exact_mod_cast heps
  exact ⟨by linarith [hs.1, hr_coords.1], by linarith [hs.2.1, hr_coords.2.1],
    by linarith [hs.2.2, hr_coords.2.2]⟩

/-- Exact Euclidean inner products of `barycenter (coordEven n m)` (for even `n`) with
`α + β`, `β`, and `α`. -/
theorem inner_barycenter_coordEven {n : ℤ} (hn : Even n) (m : ℤ) :
    6 * inner ℝ (barycenter (coordEven n m)) rootAlphaBeta = 3 * (n : ℝ) + 4 - 2 * epsParity m ∧
    6 * inner ℝ (barycenter (coordEven n m)) rootBeta = 2 - 3 * (m : ℝ) - epsParity m ∧
    6 * inner ℝ (barycenter (coordEven n m)) rootAlpha = 3 * ((n : ℝ) + m) + 2 - epsParity m := by
  have hc := barycenter_coordEven_coords hn m
  rw [inner_rootAlphaBeta, inner_rootBeta, inner_rootAlpha]
  exact ⟨by linarith [hc.1, hc.2.2], by linarith [hc.2.1, hc.2.2], by linarith [hc.1, hc.2.1]⟩

/-- Even coordinates are injective on `{n : ℤ | Even n} × ℤ`. -/
theorem coordEven_injOn {n₁ n₂ : ℤ} (hn₁ : Even n₁) (hn₂ : Even n₂) {m₁ m₂ : ℤ}
    (h : coordEven n₁ m₁ = coordEven n₂ m₂) : (n₁, m₁) = (n₂, m₂) := by
  have h1 := inner_barycenter_coordEven hn₁ m₁; have h2 := inner_barycenter_coordEven hn₂ m₂
  rw [h] at h1
  have habR : (3 * (n₁ : ℝ) + 4 - 2 * epsParity m₁ =
      3 * (n₂ : ℝ) + 4 - 2 * epsParity m₂) := by linarith [h1.1, h2.1]
  have hab : 3 * n₁ + 4 - 2 * epsParity m₁ = 3 * n₂ + 4 - 2 * epsParity m₂ := by
    exact_mod_cast habR
  have hbR : (2 - 3 * (m₁ : ℝ) - epsParity m₁ =
      2 - 3 * (m₂ : ℝ) - epsParity m₂) := by linarith [h1.2.1, h2.2.1]
  have hb : 2 - 3 * m₁ - epsParity m₁ = 2 - 3 * m₂ - epsParity m₂ := by
    exact_mod_cast hbR
  rcases epsParity_zero_or_one m₁ with hm₁ | hm₁ <;>
    rcases epsParity_zero_or_one m₂ with hm₂ | hm₂ <;> · rw [hm₁, hm₂] at hab hb; ext <;> omega

/-- The 6-state coordinate transition function for right-multiplication of `coordEven n m`
by `s k`, depending on `(m + 2 * n : ZMod 6)` and `k : ZMod 3`. -/
def coordStepEven (n m : ℤ) (k : ZMod 3) : ℤ × ℤ :=
  let j : ZMod 6 := (m + 2 * n : ℤ)
  if j = 0 then (if k = 0 then (n + 2, m - 1) else if k = 1 then (n, m + 1) else (n, m - 1))
  else if j = 1 then
    (if k = 0 then (n, m + 1) else if k = 1 then (n, m - 1) else (n - 2, m + 1))
  else if j = 2 then
    (if k = 0 then (n, m - 1) else if k = 1 then (n + 2, m - 1) else (n, m + 1))
  else if j = 3 then
    (if k = 0 then (n - 2, m + 1) else if k = 1 then (n, m + 1) else (n, m - 1))
  else if j = 4 then
    (if k = 0 then (n, m + 1) else if k = 1 then (n, m - 1) else (n + 2, m - 1))
  else (if k = 0 then (n, m - 1) else if k = 1 then (n - 2, m + 1) else (n, m + 1))
theorem coordStepEven_def (n m : ℤ) (k : ZMod 3) : coordStepEven n m k =
    let j : ZMod 6 := (m + 2 * n : ℤ)
    if j = 0 then (if k = 0 then (n + 2, m - 1) else if k = 1 then (n, m + 1) else (n, m - 1))
    else if j = 1 then
      (if k = 0 then (n, m + 1) else if k = 1 then (n, m - 1) else (n - 2, m + 1))
    else if j = 2 then
      (if k = 0 then (n, m - 1) else if k = 1 then (n + 2, m - 1) else (n, m + 1))
    else if j = 3 then
      (if k = 0 then (n - 2, m + 1) else if k = 1 then (n, m + 1) else (n, m - 1))
    else if j = 4 then
      (if k = 0 then (n, m + 1) else if k = 1 then (n, m - 1) else (n + 2, m - 1))
    else (if k = 0 then (n, m - 1) else if k = 1 then (n - 2, m + 1) else (n, m + 1)) := by rfl
theorem coordStepEven_even {n : ℤ} (hn : Even n) (m : ℤ) (k : ZMod 3) :
    Even (coordStepEven n m k).1 := by
  rw [coordStepEven_def]; dsimp only
  split_ifs <;> first | exact hn | exact hn.add even_two | exact hn.sub even_two

/-- Right multiplication `coordEven n m * s k` in terms of `coordStepEven` for even `n`. -/
theorem coordEven_mul_s {n : ℤ} (hn : Even n) (m : ℤ) (k : ZMod 3) :
    coordEven n m * s k = coordEven (coordStepEven n m k).1 (coordStepEven n m k).2 := by
  set r := (m - n) % 6
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
  have hr6 : r < 6 := Int.emod_lt_of_pos _ (by decide)
  have hbase (r0 : ℤ) (hr0_0 : 0 ≤ r0) (hr0_6 : r0 < 6) (k0 : ZMod 3) :
      coordEven 0 r0 * s k0 = coordEven (coordStepEven 0 r0 k0).1 (coordStepEven 0 r0 k0).2 := by
    rw [coordEven_def, coordEven_def, s_def, ← cs.wordProd_singleton, ← cs.wordProd_append]
    refine wordProd_eq_of_foldr fun _ _ _ ↦ ?_
    interval_cases r0 <;> rcases zmod3_eq_cases k0 with rfl | rfl | rfl <;>
      { simp only [coordStepEven_def, mul_zero, add_zero, Int.cast_zero, Int.cast_one,
          Int.cast_ofNat, zmod6_ne, zmod3_evals, ↓reduceIte]; norm_num only
        simp only [coordEvenWord_def, int_evals, neg_neg, Int.cast_zero, Int.cast_ofNat,
          Int.cast_neg, ↓reduceIte, gammaWord_zero, gammaWord_succ, deltaWord_zero,
          deltaWord_succ, zmod3_evals, List.nil_append, List.cons_append, List.foldr_cons,
          List.foldr_nil, affineStep_eval, add_sub_cancel_right, sub_add_cancel] }
  have hmod : ((m + 2 * n : ℤ) : ZMod 6) = ((r : ℤ) : ZMod 6) := by
    obtain ⟨t, rfl⟩ := hn
    rw [show m + 2 * (t + t) = r + 6 * ((m + 2 * (t + t) - r) / 6) by omega]
    push_cast; rw [show (6 : ZMod 6) = 0 by decide, zero_mul, add_zero]
  have hstep_rel :
      coordStepEven n m k = (n + (coordStepEven 0 r k).1, m - r + (coordStepEven 0 r k).2) := by
    simp only [coordStepEven_def, hmod, mul_zero, add_zero]; split_ifs <;> ext <;> dsimp <;> omega
  set a := (coordStepEven 0 r k).1; set b := (coordStepEven 0 r k).2
  have ha_ev : Even a := coordStepEven_even (by decide) r k
  have heq_step : shiftNM2 ^ (n / 2) * shiftM6 ^ ((m - n) / 6) * coordEven a b =
      coordEven (n + a) (m - r + b) := by
    rw [coordEven_eq_zpow_shift_mul ha_ev b, coordEven_eq_zpow_shift_mul (hn.add ha_ev) (m - r + b),
      show (m - r + b - (n + a)) % 6 = (b - a) % 6 by
        rw [show m - r + b - (n + a) = (b - a) + 6 * ((m - n) / 6) by omega,
          Int.add_mul_emod_self_left],
      show (n + a) / 2 = n / 2 + a / 2 by obtain ⟨t, rfl⟩ := hn; obtain ⟨u, hu⟩ := ha_ev; omega,
      show (m - r + b - (n + a)) / 6 = (m - n) / 6 + (b - a) / 6 by omega,
      zpow_add, zpow_add, ← mul_assoc _ _ (coordEven 0 ((b - a) % 6))]
    congr 1; simp only [← mul_assoc]
    rw [mul_assoc (shiftNM2 ^ (n / 2)), ← shifts_zpow_comm (a / 2) ((m - n) / 6), ← mul_assoc]
  rw [coordEven_eq_zpow_shift_mul hn m, mul_assoc, hbase r hr0 hr6 k, heq_step, hstep_rel]

/-- Every element `w ∈ Ã₂` has an even-coordinate representation `coordEven n m = w`. -/
theorem exists_coordEven (w : W) : ∃ n m : ℤ, Even n ∧ coordEven n m = w := by
  refine cs.simple_induction_right (p := fun x ↦ ∃ n m : ℤ, Even n ∧ coordEven n m = x) w
    ⟨0, 0, by decide, coordEven_zero_zero⟩ ?_
  rintro x k ⟨n, m, hn, rfl⟩; rw [← s_def]
  exact ⟨_, _, coordStepEven_even hn m k, (coordEven_mul_s hn m k).symm⟩

/-- Every element `w ∈ Ã₂` has a unique even-coordinate representation `(n, m)`. -/
theorem existsUnique_coordEven (w : W) : ∃! p : ℤ × ℤ, Even p.1 ∧ coordEven p.1 p.2 = w :=
  let ⟨n, m, hn, hnm⟩ := exists_coordEven w
  ⟨(n, m), ⟨hn, hnm⟩, fun ⟨_, _⟩ ⟨hn', h⟩ ↦ coordEven_injOn hn' hn (h.trans hnm.symm)⟩

private def deltaStepEven (j : ZMod 6) (k : ZMod 3) : ℤ × ℤ :=
  if j = 0 then (if k = 0 then (2, -1) else if k = 1 then (0, 1) else (0, -1))
  else if j = 1 then (if k = 0 then (0, 1) else if k = 1 then (0, -1) else (-2, 1))
  else if j = 2 then (if k = 0 then (0, -1) else if k = 1 then (2, -1) else (0, 1))
  else if j = 3 then (if k = 0 then (-2, 1) else if k = 1 then (0, 1) else (0, -1))
  else if j = 4 then (if k = 0 then (0, 1) else if k = 1 then (0, -1) else (2, -1))
  else (if k = 0 then (0, -1) else if k = 1 then (-2, 1) else (0, 1))

private theorem coordEven_mul_s_delta {a b : ℤ} (ha : Even a) (k : ZMod 3) :
    coordEven a b * s k = coordEven (a + (deltaStepEven ((b + 2 * a : ℤ) : ZMod 6) k).1)
      (b + (deltaStepEven ((b + 2 * a : ℤ) : ZMod 6) k).2) := by
  have hst : coordStepEven a b k = (a + (deltaStepEven ((b + 2 * a : ℤ) : ZMod 6) k).1,
      b + (deltaStepEven ((b + 2 * a : ℤ) : ZMod 6) k).2) := by
    simp only [coordStepEven_def, deltaStepEven]; split_ifs <;> ext <;> omega
  rw [coordEven_mul_s ha, hst]

private theorem deltaStepEven_fst_even : ∀ j k, Even (deltaStepEven j k).1 := by decide
private theorem deltaStepEven_m_step : ∀ (rn rm : ZMod 6), rn.val % 2 = 1 →
    let j : ZMod 6 := 2 * rn + rm + 1 - 2 * ((rm.val % 2 : ℕ) : ZMod 6)
    deltaStepEven j ((rn.val : ZMod 3) + 1 - (rm.val : ZMod 3)) =
      (if rm.val % 2 = 0 then (0, -1) else (2, -1)) ∧
    deltaStepEven j ((rn.val : ZMod 3) + 2 - (rm.val : ZMod 3)) =
      (if rm.val % 2 = 0 then (-2, 1) else (0, 1)) := by decide
private theorem deltaStepEven_two_step : ∀ (rn : ZMod 6), rn.val % 2 = 1 →
    (let d1 := deltaStepEven (2 * rn + 1) (rn.val : ZMod 3)
     let d2 := deltaStepEven (2 * rn + 1 + ((d1.2 + 2 * d1.1 : ℤ) : ZMod 6))
       ((rn.val : ZMod 3) + 1)
     d1.1 + d2.1 = 2 ∧ d1.2 + d2.2 = 0) ∧
    (let d1 := deltaStepEven (2 * rn + 1) ((rn.val : ZMod 3) - 1)
     let d2 := deltaStepEven (2 * rn + 1 + ((d1.2 + 2 * d1.1 : ℤ) : ZMod 6))
       ((rn.val : ZMod 3) - 2)
     d1.1 + d2.1 = -2 ∧ d1.2 + d2.2 = 0) := by decide

private theorem exists_eq_six_mul_add_zmod6_val (x : ℤ) :
    ∃ q : ℤ, x = 6 * q + ((x : ZMod 6).val : ℤ) := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - ((x : ZMod 6).val : ℤ)) 6).mp (by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self])
  exact ⟨q, by omega⟩
private theorem zmod6_val_cast_zmod3 (z : ℤ) :
    (((z : ZMod 6).val : ℕ) : ZMod 3) = (z : ZMod 3) := by
  obtain ⟨q, hq⟩ := exists_eq_six_mul_add_zmod6_val z; conv_rhs => rw [hq]
  push_cast; simp [zmod3_evals]
private theorem zmod6_val_mod_two_of_odd {n : ℤ} (hn : Odd n) : (n : ZMod 6).val % 2 = 1 := by
  obtain ⟨k, rfl⟩ := hn; obtain ⟨q, hq⟩ := exists_eq_six_mul_add_zmod6_val (2 * k + 1); omega
private theorem epsParity_eq_zmod6_val_mod_two (m : ℤ) :
    epsParity m = (((m : ZMod 6).val % 2 : ℕ) : ℤ) := by
  obtain ⟨q, hq⟩ := exists_eq_six_mul_add_zmod6_val m
  conv_lhs =>
    rw [show m = ((m : ZMod 6).val : ℤ) + 2 * (3 * q) by omega,
      epsParity_add_two_mul, epsParity_def]
  simp only [Int.even_natCast, Nat.even_iff]
  split_ifs <;> omega

private theorem coordEven_two_step_zero {n : ℤ} (hn : Odd n) (k₁ k₂ : ZMod 3) :
    coordEven (n + 1) (-1) * s k₁ * s k₂ =
      let j₁ : ZMod 6 := 2 * (n : ZMod 6) + 1; let d₁ := deltaStepEven j₁ k₁
      let d₂ := deltaStepEven (j₁ + ((d₁.2 + 2 * d₁.1 : ℤ) : ZMod 6)) k₂
      coordEven (n + 1 + d₁.1 + d₂.1) (-1 + d₁.2 + d₂.2) := by
  have h1 : ((-1 + 2 * (n + 1) : ℤ) : ZMod 6) = 2 * (n : ZMod 6) + 1 := by push_cast; ring
  have h2 : ∀ d : ℤ × ℤ, ((-1 + d.2 + 2 * (n + 1 + d.1) : ℤ) : ZMod 6) =
      2 * (n : ZMod 6) + 1 + ((d.2 + 2 * d.1 : ℤ) : ZMod 6) := fun d ↦ by push_cast; ring
  have hev1 := hn.add_one.add (deltaStepEven_fst_even (2 * (n : ZMod 6) + 1) k₁)
  rw [coordEven_mul_s_delta hn.add_one, h1, coordEven_mul_s_delta hev1, h2]

private theorem coordOdd_eq_prefix_mul_suffix (a b : ℤ) :
    coordOdd a b = prefixEven a * suffixEven ((a : ZMod 3) + 1) b := by
  rw [coordOdd_def, prefixEven, suffixEven, ← cs.wordProd_append]; congr 1
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;>
    simp [coordOddWord_def, ha, hb, add_assoc, one_add_one_eq_two]

private theorem coordOdd_zero_eq_coordEven_coordInv {n : ℤ} (hn : Odd n) :
    coordOdd n 0 = coordEven (n + 1) (-1) := by
  have h0 (x : ℤ) : coordOdd x 0 = prefixEven x := by
    rw [coordOdd_eq_prefix_mul_suffix, suffixEven]; simp
  rw [h0]; obtain ⟨k, rfl⟩ := hn
  induction k using Int.induction_on with
  | zero =>
    simp [prefixEven, coordEven_def, coordEvenWord_def, gammaWord_succ, gammaWord_zero,
      cs.wordProd_cons, cs.wordProd_nil, ← s_def, zmod3_evals]
  | succ t ih =>
    let m : ℤ := 2 * (t : ℤ) + 1; change prefixEven m = coordEven (m + 1) (-1) at ih
    have hm_odd : Odd m := ⟨t, rfl⟩; have hm_pos : 0 ≤ m := by omega
    have hmc : (m.toNat : ZMod 3) = (m : ZMod 3) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm_pos]
    have hstep : prefixEven (m + 2) = prefixEven m * s (m : ZMod 3) * s ((m : ZMod 3) + 1) := by
      simp only [prefixEven, hm_pos, show 0 ≤ m + 2 by omega, ↓reduceIte,
        show (m + 2).toNat = m.toNat + 2 by omega]
      rw [gammaWord_add, cs.wordProd_append, zero_add, hmc, gammaWord_succ, gammaWord_succ,
        gammaWord_zero]
      simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, mul_assoc]
    have h2 := (deltaStepEven_two_step (m : ZMod 6) (zmod6_val_mod_two_of_odd hm_odd)).1
    dsimp only at h2
    rw [show 2 * ((t : ℤ) + 1) + 1 = m + 2 by ring, hstep, ih, ← zmod6_val_cast_zmod3 m,
      coordEven_two_step_zero hm_odd]
    dsimp only; congr 1 <;> omega
  | pred t ih =>
    cases t with
    | zero =>
      simp [prefixEven, coordEven_def, coordEvenWord_def, deltaWord_succ, deltaWord_zero,
        cs.wordProd_cons, cs.wordProd_nil, ← s_def, zmod3_evals]
    | succ u =>
      let m : ℤ := 2 * (-((u + 1 : ℕ) : ℤ)) + 1; change prefixEven m = coordEven (m + 1) (-1) at ih
      have hm_odd : Odd m := ⟨-((u + 1 : ℕ) : ℤ), rfl⟩; have hm_neg : m < 0 := by omega
      have hmc : ((-m).toNat : ZMod 3) = -(m : ZMod 3) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
      have hstep : prefixEven (m - 2) =
          prefixEven m * s ((m : ZMod 3) - 1) * s ((m : ZMod 3) - 2) := by
        simp only [prefixEven, not_le.mpr hm_neg, show ¬(0 ≤ m - 2) by omega, ↓reduceIte,
          show (-(m - 2)).toNat = (-m).toNat + 2 by omega]
        rw [deltaWord_add, cs.wordProd_append, hmc,
          show (2 : ZMod 3) - -(m : ZMod 3) = (m : ZMod 3) - 1 by
            rw [show (2 : ZMod 3) = -1 by decide]; ring,
          deltaWord_succ, deltaWord_succ, deltaWord_zero]
        simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, mul_assoc]
        rw [show (m : ZMod 3) - 1 - 1 = (m : ZMod 3) - 2 by ring]
      have h2 := (deltaStepEven_two_step (m : ZMod 6) (zmod6_val_mod_two_of_odd hm_odd)).2
      dsimp only at h2
      rw [show 2 * (-((u + 1 : ℕ) : ℤ) - 1) + 1 = m - 2 by ring, hstep, ih,
        ← zmod6_val_cast_zmod3 m, coordEven_two_step_zero hm_odd]
      dsimp only; congr 1 <;> omega

private theorem coordOdd_add_one {n m : ℤ} (hm : 0 ≤ m) :
    coordOdd n (m + 1) = coordOdd n m * s ((n : ZMod 3) + 1 - (m : ZMod 3)) := by
  rw [coordOdd_eq_prefix_mul_suffix, coordOdd_eq_prefix_mul_suffix, mul_assoc]; congr 1
  simp only [suffixEven, show 0 ≤ m + 1 by omega, hm, ↓reduceIte,
    show (m + 1).toNat = m.toNat + 1 by omega, deltaWord_succ_right, cs.wordProd_append,
    cs.wordProd_singleton, ← s_def, show (m.toNat : ZMod 3) = (m : ZMod 3) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm]]

private theorem coordOdd_sub_one {n m : ℤ} (hm : m ≤ 0) :
    coordOdd n (m - 1) = coordOdd n m * s ((n : ZMod 3) + 2 - (m : ZMod 3)) := by
  rw [coordOdd_eq_prefix_mul_suffix, coordOdd_eq_prefix_mul_suffix, mul_assoc]; congr 1
  by_cases hm0 : m = 0
  · subst hm0; simp [suffixEven, gammaWord_succ, s_def, add_assoc, one_add_one_eq_two]
  · have hlt : m < 0 := lt_of_le_of_ne hm hm0
    have hcast : (n : ZMod 3) + 1 + 1 + ((-m).toNat : ZMod 3) = (n : ZMod 3) + 2 - (m : ZMod 3) :=
      by rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]; ring
    simp only [suffixEven, show ¬(0 ≤ m - 1) by omega, not_le.mpr hlt, ↓reduceIte,
      show (-(m - 1)).toNat = (-m).toNat + 1 by omega, gammaWord_succ_right, cs.wordProd_append,
      cs.wordProd_singleton, ← s_def, hcast]

private theorem coordEven_coordInv_step {n : ℤ} (hn : Odd n) (x : ℤ) :
    coordEven (coordInv n x).1 (coordInv n x).2 * s ((n : ZMod 3) + 1 - (x : ZMod 3)) =
      coordEven (coordInv n (x + 1)).1 (coordInv n (x + 1)).2 ∧
    coordEven (coordInv n x).1 (coordInv n x).2 * s ((n : ZMod 3) + 2 - (x : ZMod 3)) =
      coordEven (coordInv n (x - 1)).1 (coordInv n (x - 1)).2 := by
  let rn : ZMod 6 := (n : ZMod 6); let rm : ZMod 6 := (x : ZMod 6)
  have hms := deltaStepEven_m_step rn rm (zmod6_val_mod_two_of_odd hn)
  have hev : Even (coordInv n x).1 := (even_coordInv_fst_iff n x).mpr (Int.not_even_iff_odd.mpr hn)
  have hmod : (((coordInv n x).2 + 2 * (coordInv n x).1 : ℤ) : ZMod 6) =
      2 * rn + rm + 1 - 2 * ((rm.val % 2 : ℕ) : ZMod 6) := by
    simp only [coordInv_fst, coordInv_snd, epsParity_eq_zmod6_val_mod_two x,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_natCast]
    dsimp only [rn, rm]; ring
  have heps0 : epsParity x = if rm.val % 2 = 0 then 0 else 1 := by
    rw [epsParity_eq_zmod6_val_mod_two x]; have := Nat.mod_lt rm.val (by decide : 0 < 2)
    change (((rm.val % 2 : ℕ) : ℤ)) = _; split_ifs <;> omega
  have heps1 := epsParity_add_pm_one x 1 (Or.inl rfl)
  have heps2 : epsParity (x - 1) = 1 - epsParity x := by
    simpa [sub_eq_add_neg] using epsParity_add_pm_one x (-1) (Or.inr rfl)
  constructor <;>
    { rw [← zmod6_val_cast_zmod3 n, ← zmod6_val_cast_zmod3 x, coordEven_mul_s_delta hev, hmod]
      first | rw [hms.1] | rw [hms.2]
      split_ifs <;> simp only [coordInv_fst, coordInv_snd] <;> congr 1 <;> omega }

/-- For every odd `n` and every `m`, the independent odd-`n` tunnel coordinate `coordOdd n m`
equals `coordEven (coordInv n m).1 (coordInv n m).2` (`Shadows.tex:514-550`). -/
theorem coordOdd_eq_coordEven_coordInv {n : ℤ} (hn : Odd n) (m : ℤ) :
    coordOdd n m = coordEven (coordInv n m).1 (coordInv n m).2 := by
  induction m using Int.induction_on with
  | zero =>
    simpa [coordInv_fst, coordInv_snd, epsParity_zero] using coordOdd_zero_eq_coordEven_coordInv hn
  | succ j ih => rw [coordOdd_add_one (by omega), ih, (coordEven_coordInv_step hn (j : ℤ)).1]
  | pred j ih =>
    rw [show -(j : ℤ) - 1 = (-(j : ℤ)) - 1 by ring, coordOdd_sub_one (by omega), ih,
      (coordEven_coordInv_step hn (-(j : ℤ))).2]

@[simp] theorem coord_of_odd {n : ℤ} (hn : Odd n) (m : ℤ) :
    coord n m = coordEven (coordInv n m).1 (coordInv n m).2 := by
  rw [coord_of_odd_eq_coordOdd hn, coordOdd_eq_coordEven_coordInv hn]

theorem coord_coordInv (n m : ℤ) : coord (coordInv n m).1 (coordInv n m).2 = coord n m := by
  by_cases hn : Even n
  · rw [coord_of_even hn, coord_of_odd (Int.not_even_iff_odd.mp
      (mt (even_coordInv_fst_iff n m).mp (not_not.mpr hn))), coordInv_involutive]
  · rw [coord_of_even ((even_coordInv_fst_iff n m).mpr hn),
      coord_of_odd (Int.not_even_iff_odd.mp hn)]

/-- Every element `w ∈ Ã₂` has a unique odd-coordinate representation `coordOdd q.1 q.2 = w`. -/
theorem existsUnique_coordOdd (w : W) : ∃! q : ℤ × ℤ, Odd q.1 ∧ coordOdd q.1 q.2 = w := by
  obtain ⟨n, m, hn, hnm⟩ := exists_coordEven w
  have ho : Odd (coordInv n m).1 :=
    Int.not_even_iff_odd.mp (mt (even_coordInv_fst_iff n m).mp (not_not.mpr hn))
  refine ⟨coordInv n m, ⟨ho, by rw [coordOdd_eq_coordEven_coordInv ho, coordInv_involutive, hnm]⟩,
    fun q ⟨hq1, hq2⟩ ↦ ?_⟩
  rw [coordOdd_eq_coordEven_coordInv hq1] at hq2
  have hp := congrArg (fun z : ℤ × ℤ ↦ coordInv z.1 z.2) (coordEven_injOn
    ((even_coordInv_fst_iff q.1 q.2).mpr (Int.not_even_iff_odd.mpr hq1)) hn (hq2.trans hnm.symm))
  rwa [coordInv_involutive] at hp

/-- Every `w ∈ Ã₂` has unique even and odd coordinates related by `coordInv` (`Shadows.tex:514`).
-/
theorem existsUnique_coord_even_and_odd (w : W) :
    (∃! p : ℤ × ℤ, Even p.1 ∧ coord p.1 p.2 = w) ∧
    (∃! q : ℤ × ℤ, Odd q.1 ∧ coord q.1 q.2 = w) ∧
    (∀ p q : ℤ × ℤ, Even p.1 → coord p.1 p.2 = w → Odd q.1 → coord q.1 q.2 = w →
      q = coordInv p.1 p.2) := by
  obtain ⟨p₀, ⟨hp₀, hp₀w⟩, hp₀u⟩ := existsUnique_coordEven w
  obtain ⟨q₀, ⟨hq₀, hq₀w⟩, hq₀u⟩ := existsUnique_coordOdd w
  refine ⟨⟨p₀, ⟨hp₀, by rw [coord_of_even hp₀, hp₀w]⟩,
      fun p ⟨hp1, hp2⟩ ↦ hp₀u p ⟨hp1, by rwa [← coord_of_even hp1]⟩⟩,
    ⟨q₀, ⟨hq₀, by rw [coord_of_odd_eq_coordOdd hq₀, hq₀w]⟩,
      fun q ⟨hq1, hq2⟩ ↦ hq₀u q ⟨hq1, by rwa [← coord_of_odd_eq_coordOdd hq1]⟩⟩,
    fun p q hp1 hp2 hq1 hq2 ↦ (hq₀u q ⟨hq1, by rwa [← coord_of_odd_eq_coordOdd hq1]⟩).trans
      (hq₀u (coordInv p.1 p.2) ⟨Int.not_even_iff_odd.mp (mt (even_coordInv_fst_iff p.1 p.2).mp
        (not_not.mpr hp1)), by rw [← coord_of_odd_eq_coordOdd (Int.not_even_iff_odd.mp
          (mt (even_coordInv_fst_iff p.1 p.2).mp (not_not.mpr hp1))), coord_coordInv, hp2]⟩).symm⟩

/-! ### Tunnel membership and Section 5.1 tunnel inclusion criteria -/

private theorem mem_gammaTunnel_of_six_eq {w : W} {γ : E} {k eps t : ℤ} (heps : eps = 0 ∨ eps = 1)
    (h6 : 6 * inner ℝ (barycenter w) γ = 6 * (k : ℝ) + 2 + 2 * (eps : ℝ)) :
    w ∈ gammaTunnel γ t ↔ k = t := by
  have he : (0 : ℝ) ≤ eps ∧ (eps : ℝ) ≤ 1 := by rcases heps with rfl | rfl <;> norm_num
  rw [mem_gammaTunnel_iff]; refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ⟨by linarith, by linarith⟩⟩
  have : (t : ℤ) < k + 1 := by exact_mod_cast (by linarith : (t : ℝ) < k + 1)
  have : (k : ℤ) < t + 1 := by exact_mod_cast (by linarith : (k : ℝ) < t + 1)
  omega

/-- `coordEven n m` (with `Even n`) lies in `gammaTunnel rootAlphaBeta t` iff `n = 2 * t`. -/
theorem mem_gammaTunnel_alphaBeta_coordEven_iff {n : ℤ} (hn : Even n) (m t : ℤ) :
    coordEven n m ∈ gammaTunnel rootAlphaBeta t ↔ n = 2 * t := by
  obtain ⟨k, rfl⟩ := hn; have h6 := (inner_barycenter_coordEven ⟨k, rfl⟩ m).1
  have heps : 1 - epsParity m = 0 ∨ 1 - epsParity m = 1 := by
    rcases epsParity_zero_or_one m with hm | hm <;> [right; left] <;> omega
  rw [mem_gammaTunnel_of_six_eq heps (by rw [h6]; push_cast; ring :
    6 * inner ℝ (barycenter (coordEven (k + k) m)) rootAlphaBeta =
      6 * (k : ℝ) + 2 + 2 * ((1 - epsParity m : ℤ) : ℝ))]; omega

/-- `coordEven n m` (with `Even n`) lies in `gammaTunnel rootBeta t` iff `m + ε_m = -2 * t`. -/
theorem mem_gammaTunnel_beta_coordEven_iff {n : ℤ} (hn : Even n) (m t : ℤ) :
    coordEven n m ∈ gammaTunnel rootBeta t ↔ m + epsParity m = -2 * t := by
  obtain ⟨k, hk⟩ := even_add_epsParity m; have h6 := (inner_barycenter_coordEven hn m).2.1
  have : (m : ℝ) = 2 * (k : ℝ) - epsParity m := by exact_mod_cast (by omega : m = 2 * k - _)
  rw [mem_gammaTunnel_of_six_eq (epsParity_zero_or_one m) (by push_cast; linarith :
    6 * inner ℝ (barycenter (coordEven n m)) rootBeta =
      6 * ((-k : ℤ) : ℝ) + 2 + 2 * (epsParity m : ℝ))]; omega

/-- `coordEven n m` (with `Even n`) lies in `gammaTunnel rootAlpha t` iff `n + m - ε_m = 2 * t`.
-/
theorem mem_gammaTunnel_alpha_coordEven_iff {n : ℤ} (hn : Even n) (m t : ℤ) :
    coordEven n m ∈ gammaTunnel rootAlpha t ↔ n + m - epsParity m = 2 * t := by
  obtain ⟨k, hk⟩ := hn.add (even_sub_epsParity m); have h6 := (inner_barycenter_coordEven hn m).2.2
  have : (n : ℝ) + m = 2 * (k : ℝ) + epsParity m := by exact_mod_cast (by omega : n + m = _)
  rw [mem_gammaTunnel_of_six_eq (epsParity_zero_or_one m) (by linarith :
    6 * inner ℝ (barycenter (coordEven n m)) rootAlpha =
      6 * (k : ℝ) + 2 + 2 * (epsParity m : ℝ))]; omega

/-- Section 5.1: two even-coordinate alcoves lie in the same `(α + β)`-tunnel iff `n₁ = n₂`. -/
theorem sameTunnel_alphaBeta_coordEven_iff {n₁ n₂ : ℤ} (hn₁ : Even n₁) (hn₂ : Even n₂)
    (m₁ m₂ : ℤ) : sameTunnel rootAlphaBeta (coordEven n₁ m₁) (coordEven n₂ m₂) ↔ n₁ = n₂ := by
  simp only [sameTunnel_def, mem_gammaTunnel_alphaBeta_coordEven_iff hn₁,
    mem_gammaTunnel_alphaBeta_coordEven_iff hn₂]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ by omega, fun _ ↦ let ⟨t, _⟩ := hn₁; ⟨t, by omega, by omega⟩⟩

/-- Section 5.1 (`betatunnels`, `Shadows.tex:1072`): same `β`-tunnel iff
`m₁ + ε_{m₁} = m₂ + ε_{m₂}`. -/
theorem sameTunnel_beta_coordEven_iff {n₁ n₂ : ℤ} (hn₁ : Even n₁) (hn₂ : Even n₂) (m₁ m₂ : ℤ) :
    sameTunnel rootBeta (coordEven n₁ m₁) (coordEven n₂ m₂) ↔
      m₁ + epsParity m₁ = m₂ + epsParity m₂ := by
  simp only [sameTunnel_def, mem_gammaTunnel_beta_coordEven_iff hn₁,
    mem_gammaTunnel_beta_coordEven_iff hn₂]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ by omega,
    fun _ ↦ let ⟨k, _⟩ := even_add_epsParity m₁; ⟨-k, by omega, by omega⟩⟩

/-- Section 5.1 (`Shadows.tex:1085`): same `α`-tunnel iff
`n₁ + m₁ - ε_{m₁} = n₂ + m₂ - ε_{m₂}`. -/
theorem sameTunnel_alpha_coordEven_iff {n₁ n₂ : ℤ} (hn₁ : Even n₁) (hn₂ : Even n₂) (m₁ m₂ : ℤ) :
    sameTunnel rootAlpha (coordEven n₁ m₁) (coordEven n₂ m₂) ↔
      n₁ + m₁ - epsParity m₁ = n₂ + m₂ - epsParity m₂ := by
  simp only [sameTunnel_def, mem_gammaTunnel_alpha_coordEven_iff hn₁,
    mem_gammaTunnel_alpha_coordEven_iff hn₂]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ by omega,
    fun _ ↦ let ⟨k, _⟩ := hn₁.add (even_sub_epsParity m₁); ⟨k, by omega, by omega⟩⟩

end Papers.arxiv_2607_21054
