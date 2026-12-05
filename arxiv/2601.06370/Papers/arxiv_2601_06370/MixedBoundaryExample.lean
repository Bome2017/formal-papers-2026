module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hogancamp, Reuben Demirdjian, Daniel
   Gunlycke, "A Linear Combination of Unitaries Decomposition for the Laplace Operator",
   arXiv:2601.06370 (v1), https://arxiv.org/abs/2601.06370. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06370.GateOperators
public import Papers.arxiv_2601_06370.LaplacianOperators

/-!
# Appendix B: 2D Mixed Dirichlet--Robin Stencil Verification

Formalization of Appendix B (`ex_eq`--`ex_force`) from Hogancamp, Demirdjian, and Gunlycke
(`arXiv:2601.06370v1`):
- 2D mixed Dirichlet--Robin boundary vector `twoDimMixedBVec` ($B^2_{\mathbf{n}, (1, 3)}$),
- Stencil identity `appendixB_twoDim_mixed_stencil`,
- Boundary row-support verification `twoDimMixedBVec_boundary_row_support`, confirming that
  `b₀` enters the first $N_1 = 2^{n_1}$ rows and `b₁` enters the last $N_1 = 2^{n_1}$ rows.
-/

public section

namespace Papers.arxiv_2601_06370

open scoped BigOperators Matrix MatrixGroups

/-- 2D mixed Dirichlet--Robin boundary vector $B^2_{\mathbf{n}, (1,3)}$
(Appendix B Eq. `ex_force`). -/
noncomputable def twoDimMixedBVec (n₁ n₂ : ℕ) (g₀ g₁ : Fin (2 ^ n₂) → ℝ)
    (b₀ b₁ : Fin (2 ^ n₁) → ℝ) : Fin (2 ^ (n₁ + n₂)) → ℂ :=
  fun a ↦
    let j : Fin (2 ^ n₂) := ⟨a.1 / 2 ^ n₁, Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact a.isLt)⟩
    let i : Fin (2 ^ n₁) := ⟨a.1 % 2 ^ n₁, Nat.mod_lt _ (Nat.two_pow_pos n₁)⟩
    (-(if i.1 = 0 then ((g₀ j / hDir n₁ ^ 2 : ℝ) : ℂ) else 0) -
      (if i.1 + 1 = 2 ^ n₁ then ((g₁ j / hDir n₁ ^ 2 : ℝ) : ℂ) else 0) +
      (if j.1 = 0 then ((2 * b₀ i / hNR n₂ : ℝ) : ℂ) else 0) -
      (if j.1 + 1 = 2 ^ n₂ then ((2 * b₁ i / hNR n₂ : ℝ) : ℂ) else 0))

theorem twoDimMixedBVec_def (n₁ n₂ : ℕ) (g₀ g₁ : Fin (2 ^ n₂) → ℝ)
    (b₀ b₁ : Fin (2 ^ n₁) → ℝ) :
    twoDimMixedBVec n₁ n₂ g₀ g₁ b₀ b₁ = fun a ↦
      let j : Fin (2 ^ n₂) :=
        ⟨a.1 / 2 ^ n₁, Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact a.isLt)⟩
      let i : Fin (2 ^ n₁) := ⟨a.1 % 2 ^ n₁, Nat.mod_lt _ (Nat.two_pow_pos n₁)⟩
      (-(if i.1 = 0 then ((g₀ j / hDir n₁ ^ 2 : ℝ) : ℂ) else 0) -
        (if i.1 + 1 = 2 ^ n₁ then ((g₁ j / hDir n₁ ^ 2 : ℝ) : ℂ) else 0) +
        (if j.1 = 0 then ((2 * b₀ i / hNR n₂ : ℝ) : ℂ) else 0) -
        (if j.1 + 1 = 2 ^ n₂ then ((2 * b₁ i / hNR n₂ : ℝ) : ℂ) else 0)) := by rfl

@[simp, grind =] theorem twoDimMixedBVec_apply (n₁ n₂ : ℕ) (g₀ g₁ : Fin (2 ^ n₂) → ℝ)
    (b₀ b₁ : Fin (2 ^ n₁) → ℝ) (a : Fin (2 ^ (n₁ + n₂))) :
    twoDimMixedBVec n₁ n₂ g₀ g₁ b₀ b₁ a =
      let j : Fin (2 ^ n₂) :=
        ⟨a.1 / 2 ^ n₁, Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact a.isLt)⟩
      let i : Fin (2 ^ n₁) := ⟨a.1 % 2 ^ n₁, Nat.mod_lt _ (Nat.two_pow_pos n₁)⟩
      (-(if i.1 = 0 then ((g₀ j / hDir n₁ ^ 2 : ℝ) : ℂ) else 0) -
        (if i.1 + 1 = 2 ^ n₁ then ((g₁ j / hDir n₁ ^ 2 : ℝ) : ℂ) else 0) +
        (if j.1 = 0 then ((2 * b₀ i / hNR n₂ : ℝ) : ℂ) else 0) -
        (if j.1 + 1 = 2 ^ n₂ then ((2 * b₁ i / hNR n₂ : ℝ) : ℂ) else 0)) := by rfl

private lemma prod_index_lt {N₁ N₂ : ℕ} (j : Fin N₂) (i : Fin N₁) : j.1 * N₁ + i.1 < N₁ * N₂ := by
  calc j.1 * N₁ + i.1 < j.1 * N₁ + N₁ := Nat.add_lt_add_left i.isLt _
    _ = (j.1 + 1) * N₁ := (Nat.succ_mul j.1 N₁).symm
    _ ≤ N₂ * N₁ := Nat.mul_le_mul_right N₁ j.isLt
    _ = N₁ * N₂ := mul_comm N₂ N₁

private lemma kronEmbed_two_mulVec (n : Fin 2 → ℕ)
    (M : Matrix (Fin (2 ^ n 0)) (Fin (2 ^ n 0)) ℂ)
    (K : Matrix (Fin (2 ^ n 1)) (Fin (2 ^ n 1)) ℂ)
    (v : Fin (2 ^ n 1) → Fin (2 ^ n 0) → ℂ) (i : Fin (2 ^ n 0)) (j : Fin (2 ^ n 1)) :
    let N₁ := 2 ^ n 0; let _N₂ := 2 ^ n 1
    let hsum : ∑ k : Fin 2, n k = n 0 + n 1 := Fin.sum_univ_two n
    let uVec : Fin (2 ^ ∑ k : Fin 2, n k) → ℂ := fun b ↦
      v ⟨b.1 / N₁, Nat.div_lt_of_lt_mul (by
        rw [← pow_add]; exact hsum ▸ b.isLt)⟩ ⟨b.1 % N₁, Nat.mod_lt _ (Nat.two_pow_pos (n 0))⟩
    let a : Fin (2 ^ ∑ k : Fin 2, n k) :=
      Fin.cast (congrArg (2 ^ ·) hsum.symm)
        ⟨j.1 * N₁ + i.1, by rw [pow_add]; exact prod_index_lt j i⟩
    (kronEmbed 2 n 0 M *ᵥ uVec) a = (M *ᵥ v j) i ∧
      (kronEmbed 2 n 1 K *ᵥ uVec) a = (K *ᵥ fun j' ↦ v j' i) j := by
  intro N₁ _N₂ hsum uVec a
  have hdiv : ∀ (j' : Fin (2 ^ n 1)) (i' : Fin (2 ^ n 0)), (j'.1 * N₁ + i'.1) / N₁ = j'.1 ∧
      (j'.1 * N₁ + i'.1) % N₁ = i'.1 := fun j' i' ↦
    ⟨by rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos (n 0)), Nat.div_eq_of_lt i'.isLt, add_zero],
      by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i'.isLt]⟩
  let e : Fin (2 ^ ∑ k : Fin 2, n k) ≃ Fin (2 ^ n 1) × Fin (2 ^ n 0) :=
    { toFun := fun b ↦ (⟨b.1 / N₁, Nat.div_lt_of_lt_mul (by
        rw [← pow_add]; exact hsum ▸ b.isLt)⟩, ⟨b.1 % N₁, Nat.mod_lt _ (Nat.two_pow_pos (n 0))⟩)
      invFun := fun p ↦ Fin.cast (congrArg (2 ^ ·) hsum.symm)
        ⟨p.1.1 * N₁ + p.2.1, by rw [pow_add]; exact prod_index_lt p.1 p.2⟩
      left_inv := fun b ↦ by ext; dsimp; exact Nat.div_add_mod' b.1 N₁
      right_inv := fun ⟨p₁, p₂⟩ ↦ by
        ext <;> dsimp <;> [exact (hdiv p₁ p₂).1; exact (hdiv p₁ p₂).2] }
  have hs0' : (∑ k with k < (0 : Fin 2), n k) = 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_two]; simp
  have hs1' : (∑ k with k < (1 : Fin 2), n k) = n 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_two]; simp
  constructor
  · rw [Matrix.mulVec, dotProduct]
    refine (Fintype.sum_equiv e _ (fun p : Fin (2 ^ n 1) × Fin (2 ^ n 0) ↦
        kronEmbed 2 n 0 M a (e.symm p) * v p.1 p.2) fun b ↦ ?_).trans ?_
    · exact congrArg (· * uVec b)
        (congrArg (kronEmbed 2 n 0 M a) (e.symm_apply_apply b).symm)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hrow : ∀ j' i', kronEmbed 2 n 0 M a (e.symm (j', i')) =
        if j = j' then M i i' else 0 := fun j' i' ↦ by
      rw [kronEmbed_apply]
      simp only [hs0', pow_zero, mul_one, Nat.div_one, Nat.mod_one, and_true]
      have ha_d : a.1 / (2 ^ n 0) = j.1 := by dsimp [a, N₁]; exact (hdiv j i).1
      have ha_m : a.1 % (2 ^ n 0) = i.1 := by dsimp [a, N₁]; exact (hdiv j i).2
      have hb_d : (e.symm (j', i')).1 / (2 ^ n 0) = j'.1 := by
        dsimp [e, N₁]; exact (hdiv j' i').1
      have hb_m : (e.symm (j', i')).1 % (2 ^ n 0) = i'.1 := by
        dsimp [e, N₁]; exact (hdiv j' i').2
      change (if a.1 / (2 ^ n 0) = (e.symm (j', i')).1 / (2 ^ n 0) then
          M ⟨a.1 % (2 ^ n 0), _⟩ ⟨(e.symm (j', i')).1 % (2 ^ n 0), _⟩ else 0) = _
      simp only [ha_d, ha_m, hb_d, hb_m]
      by_cases hjj : j = j'
      · subst hjj; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (Fin.val_ne_of_ne hjj), ite_eq_right hjj]
    simp_rw [hrow, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  · rw [Matrix.mulVec, dotProduct]
    refine (Fintype.sum_equiv e _ (fun p : Fin (2 ^ n 1) × Fin (2 ^ n 0) ↦
        kronEmbed 2 n 1 K a (e.symm p) * v p.1 p.2) fun b ↦ ?_).trans ?_
    · exact congrArg (· * uVec b)
        (congrArg (kronEmbed 2 n 1 K a) (e.symm_apply_apply b).symm)
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i' j', kronEmbed 2 n 1 K a (e.symm (j', i')) =
        if i = i' then K j j' else 0 := fun i' j' ↦ by
      rw [kronEmbed_apply]
      simp only [hs1']
      have ha_d : a.1 / (2 ^ n 0) = j.1 := by dsimp [a, N₁]; exact (hdiv j i).1
      have ha_m : a.1 % (2 ^ n 0) = i.1 := by dsimp [a, N₁]; exact (hdiv j i).2
      have hb_d : (e.symm (j', i')).1 / (2 ^ n 0) = j'.1 := by
        dsimp [e, N₁]; exact (hdiv j' i').1
      have hb_m : (e.symm (j', i')).1 % (2 ^ n 0) = i'.1 := by
        dsimp [e, N₁]; exact (hdiv j' i').2
      have hdiv0a : a.1 / (2 ^ n 1 * 2 ^ n 0) = 0 :=
        Nat.div_eq_of_lt (by
          dsimp [a, N₁, _N₂]; rw [mul_comm (2 ^ n 1) (2 ^ n 0)]; exact prod_index_lt j i)
      have hdiv0b : (e.symm (j', i')).1 / (2 ^ n 1 * 2 ^ n 0) = 0 :=
        Nat.div_eq_of_lt (by
          dsimp [e, N₁, _N₂]; rw [mul_comm (2 ^ n 1) (2 ^ n 0)]; exact prod_index_lt j' i')
      change (if a.1 / (2 ^ n 1 * 2 ^ n 0) = (e.symm (j', i')).1 / (2 ^ n 1 * 2 ^ n 0) ∧
            a.1 % (2 ^ n 0) = (e.symm (j', i')).1 % (2 ^ n 0) then
          K ⟨(a.1 / (2 ^ n 0)) % (2 ^ n 1), _⟩
            ⟨((e.symm (j', i')).1 / (2 ^ n 0)) % (2 ^ n 1), _⟩ else 0) = _
      simp only [hdiv0a, hdiv0b, ha_m, hb_m, ha_d, hb_d, Nat.mod_eq_of_lt j.isLt,
        Nat.mod_eq_of_lt j'.isLt]
      by_cases hii : i = i'
      · subst hii; simp
      · simp [hii, Fin.val_ne_of_ne hii]
    simp_rw [hrow, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl

private lemma mulVec_congr_pow {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (M₁ : Matrix (Fin (2 ^ m₁)) (Fin (2 ^ m₁)) ℂ)
    (M₂ : Matrix (Fin (2 ^ m₂)) (Fin (2 ^ m₂)) ℂ)
    (hM : ∀ (a b : ℕ) (ha1 : a < 2 ^ m₁) (hb1 : b < 2 ^ m₁)
      (ha2 : a < 2 ^ m₂) (hb2 : b < 2 ^ m₂), M₁ ⟨a, ha1⟩ ⟨b, hb1⟩ = M₂ ⟨a, ha2⟩ ⟨b, hb2⟩)
    (v₁ : Fin (2 ^ m₁) → ℂ) (v₂ : Fin (2 ^ m₂) → ℂ)
    (hv : ∀ (b : ℕ) (hb1 : b < 2 ^ m₁) (hb2 : b < 2 ^ m₂), v₁ ⟨b, hb1⟩ = v₂ ⟨b, hb2⟩)
    (i₁ : Fin (2 ^ m₁)) (i₂ : Fin (2 ^ m₂)) (hi : i₁.1 = i₂.1) :
    (M₁ *ᵥ v₁) i₁ = (M₂ *ᵥ v₂) i₂ := by
  subst hm; obtain rfl : i₁ = i₂ := Fin.ext hi
  congr 1
  · ext a b; exact hM a.1 b.1 a.isLt b.isLt a.isLt b.isLt
  · ext b; exact hv b.1 b.isLt b.isLt

/-- Appendix B boundary-vector support and discrete stencil theorem (`ex_eq`--`ex_force`),
confirming that `b₀` enters the first $N_1 = 2^{n_1}$ rows and `b₁` enters the last
$N_1 = 2^{n_1}$ rows (resolving the `last N_2 rows` misprint in `main.tex:905`). -/
theorem appendixB_twoDim_mixed_stencil {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (a₀ a₁ : ℝ) (u : ℝ → ℝ → ℝ) (b₀ b₁ : Fin (2 ^ n₁) → ℝ)
    (i : Fin (2 ^ n₁)) (j : Fin (2 ^ n₂)) :
    let N₁ := 2 ^ n₁; let N₂ := 2 ^ n₂
    let g₀ : Fin N₂ → ℝ := fun j' ↦ u 0 ((j'.1 : ℝ) * hNR n₂)
    let g₁ : Fin N₂ → ℝ := fun j' ↦ u 1 ((j'.1 : ℝ) * hNR n₂)
    let a : Fin (2 ^ (n₁ + n₂)) := ⟨j.1 * N₁ + i.1, by rw [pow_add]; exact prod_index_lt j i⟩
    let hsum : ∑ k : Fin 2, ![n₁, n₂] k = n₁ + n₂ := by simp [Fin.sum_univ_two]
    let uVec : Fin (2 ^ ∑ k : Fin 2, ![n₁, n₂] k) → ℂ := fun b ↦
      Complex.ofReal (u (((b.1 % N₁ + 1 : ℕ) : ℝ) * hDir n₁) (((b.1 / N₁ : ℕ) : ℝ) * hNR n₂))
    ((L_highDim 2 ![n₁, n₂] ![0, 2] ![0, a₀] ![0, a₁] *ᵥ uVec)
        (Fin.cast (congrArg (2 ^ ·) hsum.symm) a) -
        twoDimMixedBVec n₁ n₂ g₀ g₁ b₀ b₁ a) =
      Complex.ofReal
        ((u ((i.1 : ℝ) * hDir n₁) ((j.1 : ℝ) * hNR n₂) -
            2 * u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) ((j.1 : ℝ) * hNR n₂) +
            u (((i.1 + 2 : ℕ) : ℝ) * hDir n₁) ((j.1 : ℝ) * hNR n₂)) / hDir n₁ ^ 2 +
          if j.1 = 0 then
            (2 / hNR n₂) * ((u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) (hNR n₂) -
              u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) 0) / hNR n₂ +
              a₀ * u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) 0 - b₀ i)
          else if j.1 + 1 = N₂ then
            -(2 / hNR n₂) * ((u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) 1 -
              u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) (((N₂ - 2 : ℕ) : ℝ) * hNR n₂)) / hNR n₂ +
              a₁ * u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) 1 - b₁ i)
          else
            (u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) (((j.1 - 1 : ℕ) : ℝ) * hNR n₂) -
              2 * u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) ((j.1 : ℝ) * hNR n₂) +
              u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) (((j.1 + 1 : ℕ) : ℝ) * hNR n₂)) / hNR n₂ ^ 2) := by
  intro N₁ N₂ g₀ g₁ a hsum uVec
  let v : Fin N₂ → Fin N₁ → ℂ := fun j' i' ↦
    Complex.ofReal (u (((i'.1 + 1 : ℕ) : ℝ) * hDir n₁) ((j'.1 : ℝ) * hNR n₂))
  let n : Fin 2 → ℕ := ![n₁, n₂]
  have hn0 : n 0 = n₁ := Matrix.cons_val_zero n₁ ![n₂]
  have hn1 : n 1 = n₂ := Matrix.cons_val_one n₁ ![n₂]
  let i₀ : Fin (2 ^ n 0) := i.cast (congrArg (2 ^ ·) hn0.symm)
  let j₀ : Fin (2 ^ n 1) := j.cast (congrArg (2 ^ ·) hn1.symm)
  let v₀ : Fin (2 ^ n 1) → Fin (2 ^ n 0) → ℂ := fun j' i' ↦
    Complex.ofReal (u (((i'.1 + 1 : ℕ) : ℝ) * hDir n₁) ((j'.1 : ℝ) * hNR n₂))
  let M₀ := laplacian1D (n 0) (![0, 2] 0) (![0, a₀] 0) (![0, a₁] 0)
  let K₀ := laplacian1D (n 1) (![0, 2] 1) (![0, a₀] 1) (![0, a₁] 1)
  have hk := kronEmbed_two_mulVec n M₀ K₀ v₀ i₀ j₀
  have huEq : (fun b : Fin (2 ^ ∑ k, n k) ↦
      v₀ ⟨b.1 / 2 ^ n 0, Nat.div_lt_of_lt_mul (by
        rw [← pow_add]; exact (Fin.sum_univ_two n) ▸ b.isLt)⟩
        ⟨b.1 % 2 ^ n 0, Nat.mod_lt _ (Nat.two_pow_pos (n 0))⟩) = uVec := by
    ext b; simp only [v₀, uVec, N₁, hn0]
  have haEq : Fin.cast (congrArg (2 ^ ·) (Fin.sum_univ_two n).symm)
      ⟨j₀.1 * 2 ^ n 0 + i₀.1, by rw [pow_add]; exact prod_index_lt j₀ i₀⟩ =
      Fin.cast (congrArg (2 ^ ·) hsum.symm) a := by
    ext; simp [a, N₁, hn0, i₀, j₀]
  have hM0_eq : (M₀ *ᵥ v₀ j₀) i₀ = (L_dir n₁ *ᵥ v j) i := by
    refine mulVec_congr_pow hn0 M₀ (L_dir n₁) (fun a' b' ha1 hb1 ha2 hb2 ↦ ?_)
      (v₀ j₀) (v j) (fun b' hb1 hb2 ↦ rfl) i₀ i rfl
    dsimp [M₀]; rw [laplacian1D_def]
    change L_dir (n 0) ⟨a', ha1⟩ ⟨b', hb1⟩ = L_dir n₁ ⟨a', ha2⟩ ⟨b', hb2⟩
    exact (by rintro m rfl ha hb; rfl :
      ∀ (m : ℕ) (_ : m = n₁) (ha : a' < 2 ^ m) (hb : b' < 2 ^ m),
        L_dir m ⟨a', ha⟩ ⟨b', hb⟩ = L_dir n₁ ⟨a', ha2⟩ ⟨b', hb2⟩) (n 0) hn0 ha1 hb1
  have hK0_eq : (K₀ *ᵥ fun j' ↦ v₀ j' i₀) j₀ = (L_nr n₂ a₀ a₁ *ᵥ fun j' ↦ v j' i) j := by
    refine mulVec_congr_pow hn1 K₀ (L_nr n₂ a₀ a₁) (fun a' b' ha1 hb1 ha2 hb2 ↦ ?_)
      (fun j' ↦ v₀ j' i₀) (fun j' ↦ v j' i) (fun b' hb1 hb2 ↦ rfl) j₀ j rfl
    dsimp [K₀]; rw [laplacian1D_def]
    change L_nr (n 1) (![0, a₀] 1) (![0, a₁] 1) ⟨a', ha1⟩ ⟨b', hb1⟩ =
      L_nr n₂ a₀ a₁ ⟨a', ha2⟩ ⟨b', hb2⟩
    rw [Matrix.cons_val_one, Matrix.cons_val_one]
    exact (by rintro m rfl ha hb; rfl :
      ∀ (m : ℕ) (_ : m = n₂) (ha : a' < 2 ^ m) (hb : b' < 2 ^ m),
        L_nr m a₀ a₁ ⟨a', ha⟩ ⟨b', hb⟩ = L_nr n₂ a₀ a₁ ⟨a', ha2⟩ ⟨b', hb2⟩) (n 1) hn1 ha1 hb1
  have hLhd : ((L_highDim 2 ![n₁, n₂] ![0, 2] ![0, a₀] ![0, a₁] *ᵥ uVec)
      (Fin.cast (congrArg (2 ^ ·) hsum.symm) a)) =
      (L_dir n₁ *ᵥ v j) i + (L_nr n₂ a₀ a₁ *ᵥ fun j' ↦ v j' i) j := by
    change ((L_highDim 2 n ![0, 2] ![0, a₀] ![0, a₁] *ᵥ uVec)
      (Fin.cast (congrArg (2 ^ ·) hsum.symm) a)) = _
    rw [L_highDim_def, Fin.sum_univ_two (f := fun k : Fin 2 ↦
      kronEmbed 2 n k (laplacian1D (n k) (![0, 2] k) (![0, a₀] k) (![0, a₁] k))),
      Matrix.add_mulVec, Pi.add_apply, ← huEq, ← haEq]
    change (kronEmbed 2 n 0 M₀ *ᵥ _) _ + (kronEmbed 2 n 1 K₀ *ᵥ _) _ = _
    rw [hk.1, hk.2, hM0_eq, hK0_eq]
  rw [hLhd]
  have ha_div : a.1 / N₁ = j.1 := by
    dsimp [a]; rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos n₁), Nat.div_eq_of_lt i.isLt,
      add_zero]
  have ha_mod : a.1 % N₁ = i.1 := by
    dsimp [a]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hx := L_dir_mulVec_sub_boundary hn₁ (fun x ↦ u x ((j.1 : ℝ) * hNR n₂)) i
  rw [sub_eq_iff_eq_add] at hx
  have hh3 : (hNR n₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hNR_ne_zero hn₂)
  have hN2_1 : ((N₂ - 1 : ℕ) : ℝ) * hNR n₂ = 1 := by
    rw [hNR_def]; dsimp [N₂]; rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast
    have : (2 : ℝ) ^ n₂ - 1 ≠ 0 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n₂ := by gcongr; norm_num
      linarith
    field_simp
  have h2N2 : 2 ≤ N₂ := by simpa [N₂] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn₂
  have hy : (L_nr n₂ a₀ a₁ *ᵥ fun j' ↦ v j' i) j -
      (if j.1 = 0 then ((2 * b₀ i / hNR n₂ : ℝ) : ℂ) else 0) +
      (if j.1 + 1 = N₂ then ((2 * b₁ i / hNR n₂ : ℝ) : ℂ) else 0) =
      Complex.ofReal (if j.1 = 0 then
        (2 / hNR n₂) * ((u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) (hNR n₂) -
          u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) 0) / hNR n₂ +
          a₀ * u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) 0 - b₀ i)
      else if j.1 + 1 = N₂ then
        -(2 / hNR n₂) * ((u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) 1 -
          u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) (((N₂ - 2 : ℕ) : ℝ) * hNR n₂)) / hNR n₂ +
          a₁ * u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) 1 - b₁ i)
      else
        (u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) (((j.1 - 1 : ℕ) : ℝ) * hNR n₂) -
          2 * u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) ((j.1 : ℝ) * hNR n₂) +
          u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) (((j.1 + 1 : ℕ) : ℝ) * hNR n₂)) / hNR n₂ ^ 2) := by
    rw [L_nr_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    by_cases hj0 : j.1 = 0
    · let k0 : Fin N₂ := ⟨0, Nat.two_pow_pos _⟩; let k1 : Fin N₂ := ⟨1, h2N2⟩
      have hk01 : k0 ≠ k1 := by simp [k0, k1]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0),
        ← Finset.add_sum_erase (Finset.univ.erase k0) _
          (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩)]
      have hrem : ∑ j' ∈ (Finset.univ.erase k0).erase k1, A_nr n₂ a₀ a₁ j j' * v j' i = 0 :=
        Finset.sum_eq_zero fun j' hj' ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hj'
          have h0 : j'.1 ≠ 0 := fun h ↦ hj'.2.1 (Fin.ext h)
          have h1 : j'.1 ≠ 1 := fun h ↦ hj'.1 (Fin.ext h)
          rw [A_nr_apply, ite_eq_right (show ¬(j.1 = 0 ∧ j'.1 = 0) by omega),
            ite_eq_right (show ¬(j.1 = 0 ∧ j'.1 = 1) by omega),
            ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ j'.1 + 2 = 2 ^ n₂) by omega),
            ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ j'.1 + 1 = 2 ^ n₂) by omega),
            A_dir_apply, Matrix.poissonTridiag_apply,
            ite_eq_right (show ¬(j.1 = j'.1) by omega),
            ite_eq_right (show ¬(j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1) by omega),
            Complex.ofReal_zero, neg_zero, zero_mul]
      rw [hrem, add_zero, A_nr_apply, A_nr_apply,
        ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ k0.1 + 2 = 2 ^ n₂) by dsimp [k0]; omega),
        ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ k0.1 + 1 = 2 ^ n₂) by dsimp [k0]; omega),
        ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ k1.1 + 2 = 2 ^ n₂) by dsimp [k1]; omega),
        ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ k1.1 + 1 = 2 ^ n₂) by dsimp [k1]; omega),
        A_dir_apply, A_dir_apply, Matrix.poissonTridiag_apply, Matrix.poissonTridiag_apply,
        ite_eq_left (by dsimp [k0]; omega), ite_eq_right (by dsimp [k1]; omega),
        ite_eq_left (by dsimp [k1]; omega)]
      simp only [hj0, k0, k1, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, ↓reduceIte,
        show ¬(0 + 1 = N₂) by omega, v]
      push_cast; field_simp; ring
    · by_cases hjl : j.1 + 1 = N₂
      · have hp1 : N₂ - 2 < N₂ := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
        have hp2 : N₂ - 1 < N₂ := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
        let km2 : Fin N₂ := ⟨N₂ - 2, hp1⟩; let km1 : Fin N₂ := ⟨N₂ - 1, hp2⟩
        have hkm : km2 ≠ km1 := Fin.ne_of_val_ne (by dsimp [km2, km1]; omega)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ km2),
          ← Finset.add_sum_erase (Finset.univ.erase km2) _
            (Finset.mem_erase.mpr ⟨hkm.symm, Finset.mem_univ km1⟩)]
        have hrem : ∑ j' ∈ (Finset.univ.erase km2).erase km1, A_nr n₂ a₀ a₁ j j' * v j' i = 0 :=
          Finset.sum_eq_zero fun j' hj' ↦ by
            rw [Finset.mem_erase, Finset.mem_erase] at hj'
            have h1 : j'.1 + 2 ≠ N₂ := fun h ↦ hj'.2.1 (Fin.ext (by dsimp [km2]; omega))
            have h2' : j'.1 + 1 ≠ N₂ := fun h ↦ hj'.1 (Fin.ext (by dsimp [km1]; omega))
            rw [A_nr_apply, ite_eq_right (show ¬(j.1 = 0 ∧ j'.1 = 0) by omega),
              ite_eq_right (show ¬(j.1 = 0 ∧ j'.1 = 1) by omega),
              ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ j'.1 + 2 = 2 ^ n₂) by omega),
              ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ j'.1 + 1 = 2 ^ n₂) by omega),
              A_dir_apply, Matrix.poissonTridiag_apply,
              ite_eq_right (show ¬(j.1 = j'.1) by omega),
              ite_eq_right (show ¬(j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1) by omega),
              Complex.ofReal_zero, neg_zero, zero_mul]
        rw [hrem, add_zero, A_nr_apply, A_nr_apply,
          ite_eq_left (show j.1 + 1 = 2 ^ n₂ ∧ km2.1 + 2 = 2 ^ n₂ by dsimp [km2]; omega),
          ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ km1.1 + 2 = 2 ^ n₂) by dsimp [km1]; omega),
          ite_eq_left (show j.1 + 1 = 2 ^ n₂ ∧ km1.1 + 1 = 2 ^ n₂ by dsimp [km1]; omega)]
        simp only [hj0, hjl, km2, km1, false_and, ↓reduceIte, v]
        rw [hN2_1]; push_cast; field_simp; ring
      · have hm1_lt : j.1 - 1 < N₂ := by omega
        have hp1_lt : j.1 + 1 < N₂ := by omega
        let jm1 : Fin N₂ := ⟨j.1 - 1, hm1_lt⟩; let jp1 : Fin N₂ := ⟨j.1 + 1, hp1_lt⟩
        have hjm : j ≠ jm1 := Fin.ne_of_val_ne (by dsimp [jm1]; omega)
        have hjp : j ≠ jp1 := Fin.ne_of_val_ne (by dsimp [jp1]; omega)
        have hmp : jm1 ≠ jp1 := Fin.ne_of_val_ne (by dsimp [jm1, jp1]; omega)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jm1),
          ← Finset.add_sum_erase (Finset.univ.erase jm1) _
            (Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩),
          ← Finset.add_sum_erase ((Finset.univ.erase jm1).erase j) _
            (Finset.mem_erase.mpr ⟨hjp.symm, Finset.mem_erase.mpr ⟨hmp.symm, Finset.mem_univ jp1⟩⟩)]
        have hrem : ∑ j' ∈ ((Finset.univ.erase jm1).erase j).erase jp1,
            A_nr n₂ a₀ a₁ j j' * v j' i = 0 := Finset.sum_eq_zero fun j' hj' ↦ by
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj'
          have ha : j'.1 ≠ j.1 - 1 := fun h ↦ hj'.2.2.1 (Fin.ext h)
          have hb : j'.1 ≠ j.1 := fun h ↦ hj'.2.1 (Fin.ext h)
          have hc' : j'.1 ≠ j.1 + 1 := fun h ↦ hj'.1 (Fin.ext h)
          rw [A_nr_apply, ite_eq_right (show ¬(j.1 = 0 ∧ j'.1 = 0) by omega),
            ite_eq_right (show ¬(j.1 = 0 ∧ j'.1 = 1) by omega),
            ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ j'.1 + 2 = 2 ^ n₂) by omega),
            ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ j'.1 + 1 = 2 ^ n₂) by omega),
            A_dir_apply, Matrix.poissonTridiag_apply,
            ite_eq_right (show ¬(j.1 = j'.1) by omega),
            ite_eq_right (show ¬(j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1) by omega),
            Complex.ofReal_zero, neg_zero, zero_mul]
        rw [hrem, add_zero, A_nr_apply, A_nr_apply, A_nr_apply,
          ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ jm1.1 + 2 = 2 ^ n₂) by dsimp [jm1]; omega),
          ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ jm1.1 + 1 = 2 ^ n₂) by dsimp [jm1]; omega),
          ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ j.1 + 2 = 2 ^ n₂) by omega),
          ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ j.1 + 1 = 2 ^ n₂) by omega),
          ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ jp1.1 + 2 = 2 ^ n₂) by dsimp [jp1]; omega),
          ite_eq_right (show ¬(j.1 + 1 = 2 ^ n₂ ∧ jp1.1 + 1 = 2 ^ n₂) by dsimp [jp1]; omega),
          A_dir_apply, A_dir_apply, A_dir_apply, Matrix.poissonTridiag_apply,
          Matrix.poissonTridiag_apply, Matrix.poissonTridiag_apply,
          ite_eq_right (show ¬(j.1 = jm1.1) by dsimp [jm1]; omega),
          ite_eq_left (show j.1 + 1 = jm1.1 ∨ jm1.1 + 1 = j.1 by dsimp [jm1]; omega),
          ite_eq_left rfl,
          ite_eq_right (show ¬(j.1 = jp1.1) by dsimp [jp1]; omega),
          ite_eq_left (show j.1 + 1 = jp1.1 ∨ jp1.1 + 1 = j.1 by dsimp [jp1]; omega)]
        simp only [hj0, hjl, jm1, jp1, false_and, ↓reduceIte, v]
        push_cast; field_simp; ring
  have hB : twoDimMixedBVec n₁ n₂ g₀ g₁ b₀ b₁ a =
      (-(if i.1 = 0 then ((g₀ j / hDir n₁ ^ 2 : ℝ) : ℂ) else 0) -
        (if i.1 + 1 = N₁ then ((g₁ j / hDir n₁ ^ 2 : ℝ) : ℂ) else 0)) +
      (if j.1 = 0 then ((2 * b₀ i / hNR n₂ : ℝ) : ℂ) else 0) -
      (if j.1 + 1 = N₂ then ((2 * b₁ i / hNR n₂ : ℝ) : ℂ) else 0) := by
    rw [twoDimMixedBVec_apply]
    dsimp only [N₁, N₂] at ha_div ha_mod ⊢
    simp only [ha_div, ha_mod]
  have h1 : (L_dir n₁ *ᵥ v j) i -
      (-(if i.1 = 0 then ((g₀ j / hDir n₁ ^ 2 : ℝ) : ℂ) else 0) -
        (if i.1 + 1 = N₁ then ((g₁ j / hDir n₁ ^ 2 : ℝ) : ℂ) else 0)) =
      Complex.ofReal ((u ((i.1 : ℝ) * hDir n₁) ((j.1 : ℝ) * hNR n₂) -
        2 * u (((i.1 + 1 : ℕ) : ℝ) * hDir n₁) ((j.1 : ℝ) * hNR n₂) +
        u (((i.1 + 2 : ℕ) : ℝ) * hDir n₁) ((j.1 : ℝ) * hNR n₂)) / hDir n₁ ^ 2) := by
    rw [hx, dirichletBoundaryVec_apply]; dsimp only [g₀, g₁]
    by_cases hi0 : i.1 = 0 <;> by_cases hil : i.1 + 1 = N₁
    · have h2 : 2 ≤ N₁ := by simpa [N₁] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn₁
      omega
    · rw [ite_eq_left hi0, ite_eq_right hil]; ring
    · rw [ite_eq_right hi0, ite_eq_left hil]; ring
    · rw [ite_eq_right hi0, ite_eq_right hil]; ring
  rw [hB, Complex.ofReal_add, ← h1, ← hy]; ring

/-- Row-support verification for Appendix B Eq. `ex_force`: `b₀` acts on the first `N₁ = 2 ^ n₁`
rows (`a < N₁`) and `b₁` acts on the last `N₁ = 2 ^ n₁` rows (`N₁ * (N₂ - 1) ≤ a`). -/
theorem twoDimMixedBVec_boundary_row_support (n₁ n₂ : ℕ) (b₀ b₁ : Fin (2 ^ n₁) → ℝ)
    (a : Fin (2 ^ (n₁ + n₂))) :
    (a.1 ≥ 2 ^ n₁ → twoDimMixedBVec n₁ n₂ 0 0 b₀ 0 a = 0) ∧
      (a.1 < 2 ^ n₁ * (2 ^ n₂ - 1) → twoDimMixedBVec n₁ n₂ 0 0 0 b₁ a = 0) := by
  have hp1 : 0 < 2 ^ n₁ := Nat.two_pow_pos n₁
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have hge : 1 ≤ a.1 / 2 ^ n₁ := (Nat.le_div_iff_mul_le hp1).mpr (by simpa using ha)
    have hne : a.1 / 2 ^ n₁ ≠ 0 := by omega
    rw [twoDimMixedBVec_apply]; dsimp only
    simp only [Pi.zero_apply, zero_div, mul_zero, Complex.ofReal_zero, ite_self, neg_zero,
      sub_zero, ite_eq_right hne, zero_add]
  · have hlt : a.1 / 2 ^ n₁ < 2 ^ n₂ - 1 :=
      (Nat.div_lt_iff_lt_mul hp1).mpr (by simpa [mul_comm] using ha)
    have hp2 : 0 < 2 ^ n₂ := Nat.two_pow_pos n₂
    have hne : a.1 / 2 ^ n₁ + 1 ≠ 2 ^ n₂ := by omega
    rw [twoDimMixedBVec_apply]; dsimp only
    simp only [Pi.zero_apply, zero_div, mul_zero, Complex.ofReal_zero, ite_self, neg_zero,
      sub_zero, add_zero, ite_eq_right hne]

end Papers.arxiv_2601_06370
