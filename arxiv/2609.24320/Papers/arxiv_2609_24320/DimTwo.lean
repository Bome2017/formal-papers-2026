module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Oleksandr O. Pypka,
   Mykola M. Semko, "Automorphism Groups of Three-Dimensional Leibniz Algebras: A Complete
   Description", arXiv:2609.24320, https://arxiv.org/abs/2609.24320. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24320.Models
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Automorphism Groups of Three-Dimensional Leibniz Algebras with Two-Dimensional Leibniz Kernel

This module formalizes Section 5 (`thm:L14`, `thm:L16`) and Table 2 (`tab:summary`) of
`arXiv:2609.24320`, describing the automorphism groups of the five three-dimensional non-Lie left
Leibniz algebras `L₁₂`, `L₁₃`, `L₁₄(ρ)`, `L₁₅`, and `L₁₆(β, γ)` with two-dimensional Leibniz
kernel under standard Lean axioms.

## Main declarations

- `matL12`, `xi_L12_mem_iff`, `autL12NormalSubgroup`, `autL12DiagSubgroup`, `autL12DiagMulEquiv`,
  `autL12SemidirectMulEquiv`: matrix description and decomposition `N₁₂ ⋊ Fˣ ≃* Aut(L₁₂)`.
- `matL13`, `xi_L13_mem_iff`, `autL13MulEquiv`: matrix description and `F⁺ × Fˣ ≃* Aut(L₁₃)`.
- `matL14One`, `xi_L14_one_mem_iff`, `autL14OneMulEquiv`, `matL14Generic`, `xi_L14_generic_mem_iff`,
  `autL14GenericMulEquiv`, `matL14Minus`, `xi_L14_minus_mem_iff`, `swapUnitsAct`,
  `autL14MinusMulEquiv`: complete trichotomy for `Aut(L₁₄(ρ))` (`GL₂(F)`, `Fˣ × Fˣ`, and
  `(Fˣ × Fˣ) ⋊ ℤˣ`).
- `matL15`, `xi_L15_mem_iff`, `autL15MulEquiv`: matrix description and `F⁺ × Fˣ ≃* Aut(L₁₅)`.
- `polyL16`, `beta_ne_zero_of_irreducible`, `matL16Plus`, `matL16Minus`, `xi_L16_generic_mem_iff`,
  `autL16GenericMulEquiv`, `xi_L16_zero_mem_iff`, `conjRootAlgEquivL16`, `conjRootUnitsActL16`,
  `autL16ZeroMulEquiv`: explicit `3 × 3` matrix forms and `Eˣ` / `Eˣ ⋊ ℤˣ` decompositions for
  `Aut(L₁₆(β, γ))`.

## Source correspondence

- `automorphism_groups_3d_leibniz.tex`, :
  `xi_L14_one_mem_iff`, `autL14OneMulEquiv`, `xi_L14_generic_mem_iff`, `autL14GenericMulEquiv`,
  `xi_L14_minus_mem_iff`, `autL14MinusMulEquiv`.
- `automorphism_groups_3d_leibniz.tex`, :
  `beta_ne_zero_of_irreducible`, `xi_L16_generic_mem_iff`, `autL16GenericMulEquiv`,
  `xi_L16_zero_mem_iff`, `autL16ZeroMulEquiv`.
- `automorphism_groups_3d_leibniz.tex`, :
  `xi_L12_mem_iff`, `autL12SemidirectMulEquiv`, `xi_L13_mem_iff`, `autL13MulEquiv`,
  `xi_L15_mem_iff`, `autL15MulEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24320

universe u

section DimTwo

variable {F : Type u} [Field F]

/-! ### Common bracket-preservation, matrix, and group-isomorphism helpers -/

omit [Field F] in
private theorem cons3_zero (x y z : F) : (![x, y, z] : Fin 3 → F) 0 = x := rfl
omit [Field F] in
private theorem cons3_one (x y z : F) : (![x, y, z] : Fin 3 → F) 1 = y := rfl
omit [Field F] in
private theorem cons3_two (x y z : F) : (![x, y, z] : Fin 3 → F) 2 = z := rfl

private theorem mat3_mul_apply (A B : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, add_assoc]

omit [Field F] in
private theorem mat3_eq_of_entries {M N : Matrix (Fin 3) (Fin 3) F}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]

private theorem xi_bracket_entry {c : Fin 3 → Fin 3 → Fin 3 → F} {M : Matrix (Fin 3) (Fin 3) F}
    (hlie : ∀ i j : Fin 3,
      ⁅(⟨M.col i⟩ : Leibniz3 F c), (⟨M.col j⟩ : Leibniz3 F c)⁆ =
        Leibniz3.mk (Matrix.mulVec M (fun k ↦ c i j k))) (i j m : Fin 3) :
    ∑ p : Fin 3, ∑ q : Fin 3, M p i * M q j * c p q m = ∑ k : Fin 3, M m k * c i j k := by
  have h := congrArg (fun v : Leibniz3 F c ↦ v.vec m) (hlie i j)
  simpa [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct] using h

private theorem top_row_zeros_of_leftCenter {c : Fin 3 → Fin 3 → Fin 3 → F}
    (hc0 : ∀ i j k : Fin 3, i ≠ 0 → c i j k = 0) (hc001 : c 0 0 1 = 1)
    {M : Matrix (Fin 3) (Fin 3) F} (hdet : M.det ≠ 0)
    (hlie : ∀ i j : Fin 3,
      ⁅(⟨M.col i⟩ : Leibniz3 F c), (⟨M.col j⟩ : Leibniz3 F c)⁆ =
        Leibniz3.mk (Matrix.mulVec M (fun k ↦ c i j k))) :
    M 0 1 = 0 ∧ M 0 2 = 0 := by
  have hcol : ∀ i : Fin 3, i ≠ 0 → M 0 i = 0 := by
    intro i hi; by_contra h0i
    have hrow : ∀ j : Fin 3, M 0 j * c 0 0 1 + M 1 j * c 0 1 1 + M 2 j * c 0 2 1 = 0 := by
      intro j
      have hj := xi_bracket_entry hlie i j 1
      simp only [Fin.sum_univ_three, hc0 i j 0 hi, hc0 i j 1 hi, hc0 i j 2 hi,
        hc0 1 0 1 (by decide), hc0 1 1 1 (by decide), hc0 1 2 1 (by decide),
        hc0 2 0 1 (by decide), hc0 2 1 1 (by decide), hc0 2 2 1 (by decide)] at hj
      exact (mul_eq_zero.mp (by linear_combination hj :
        M 0 i * (M 0 j * c 0 0 1 + M 1 j * c 0 1 1 + M 2 j * c 0 2 1) = 0)).resolve_left h0i
    have hd := congrArg (fun x ↦ x * M.det) hc001
    rw [one_mul, Matrix.det_fin_three] at hd
    apply hdet; rw [Matrix.det_fin_three]
    linear_combination (M 1 1 * M 2 2 - M 1 2 * M 2 1) * hrow 0 -
      (M 1 0 * M 2 2 - M 1 2 * M 2 0) * hrow 1 +
      (M 1 0 * M 2 1 - M 1 1 * M 2 0) * hrow 2 - hd
  exact ⟨hcol 1 (by decide), hcol 2 (by decide)⟩

private theorem lie_of_leftCenter_cols {c : Fin 3 → Fin 3 → Fin 3 → F}
    (hc0 : ∀ i j k : Fin 3, i ≠ 0 → c i j k = 0)
    {M : Matrix (Fin 3) (Fin 3) F} (h01 : M 0 1 = 0) (h02 : M 0 2 = 0)
    (h0 : ∀ j m : Fin 3,
      ∑ p : Fin 3, ∑ q : Fin 3, M p 0 * M q j * c p q m = ∑ k : Fin 3, M m k * c 0 j k) :
    ∀ i j : Fin 3,
      ⁅(⟨M.col i⟩ : Leibniz3 F c), (⟨M.col j⟩ : Leibniz3 F c)⁆ =
        Leibniz3.mk (Matrix.mulVec M (fun k ↦ c i j k)) := by
  intro i j; fin_cases i
  · ext m; simpa [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct] using h0 j m
  · ext m; simp [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h01,
      hc0 1, hc0 2]
  · ext m; simp [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h02,
      hc0 1, hc0 2]

/-- Isomorphism `H ≃* Aut(Leibniz3 F c)` from an injective homomorphism matching `Ξ`. -/
noncomputable def mulEquivOfXi {c : Fin 3 → Fin 3 → Fin 3 → F}
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m)
    {H : Type*} [Group H] (φ : H →* Matrix.GeneralLinearGroup (Fin 3) F)
    (hφ : Function.Injective φ)
    (himg : ∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : @LeibnizEquiv F (Leibniz3 F c) (Leibniz3 F c) _
          (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac)
          (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac),
        (Leibniz3.xi c hjac f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      ∃ h : H, (φ h : Matrix.GeneralLinearGroup (Fin 3) F).val = M) :
    H ≃* @LeibnizEquiv F (Leibniz3 F c) (Leibniz3 F c) _
      (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac)
      (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac) := by
  have htoF : ∀ h : H, Leibniz3.xi c hjac ((himg (φ h).val).mpr ⟨h, rfl⟩).choose = φ h :=
    fun h ↦ Units.ext ((himg (φ h).val).mpr ⟨h, rfl⟩).choose_spec
  have hinvF : ∀ f : @LeibnizEquiv F (Leibniz3 F c) (Leibniz3 F c) _
      (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac)
      (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac),
      φ ((himg (Leibniz3.xi c hjac f).val).mp ⟨f, rfl⟩).choose = Leibniz3.xi c hjac f :=
    fun f ↦ Units.ext ((himg (Leibniz3.xi c hjac f).val).mp ⟨f, rfl⟩).choose_spec
  exact { toFun := fun h ↦ ((himg (φ h).val).mpr ⟨h, rfl⟩).choose
          invFun := fun f ↦ ((himg (Leibniz3.xi c hjac f).val).mp ⟨f, rfl⟩).choose
          left_inv := fun h ↦ hφ (by rw [hinvF, htoF])
          right_inv := fun f ↦ Leibniz3.xi_injective c hjac (by rw [htoF, hinvF])
          map_mul' := fun h₁ h₂ ↦ Leibniz3.xi_injective c hjac (by
            rw [htoF (h₁ * h₂), map_mul, map_mul, htoF h₁, htoF h₂]) }

/-- Isomorphism `H ≃* S` onto a subgroup `S ≤ Aut(Leibniz3 F c)` via `Ξ`. -/
noncomputable def mulEquivSubgroupOfXi {c : Fin 3 → Fin 3 → Fin 3 → F}
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m)
    {H : Type*} [Group H]
    (S : Subgroup (@LeibnizEquiv F (Leibniz3 F c) (Leibniz3 F c) _
      (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac)
      (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac)))
    (φ : H →* Matrix.GeneralLinearGroup (Fin 3) F) (hφ : Function.Injective φ)
    (hmem : ∀ f, f ∈ S ↔ ∃ h : H, (φ h : Matrix.GeneralLinearGroup (Fin 3) F).val =
      (Leibniz3.xi c hjac f : Matrix.GeneralLinearGroup (Fin 3) F).val)
    (hsurj : ∀ h : H, ∃ f,
      (Leibniz3.xi c hjac f : Matrix.GeneralLinearGroup (Fin 3) F).val =
        (φ h : Matrix.GeneralLinearGroup (Fin 3) F).val) :
    H ≃* S := by
  let toS : H → S := fun h ↦
    ⟨(hsurj h).choose, (hmem (hsurj h).choose).mpr ⟨h, (hsurj h).choose_spec.symm⟩⟩
  have htoS : ∀ h : H, Leibniz3.xi c hjac (toS h : _) = φ h :=
    fun h ↦ Units.ext (hsurj h).choose_spec
  have hinvS : ∀ s : S, φ ((hmem s.1).mp s.2).choose = Leibniz3.xi c hjac s.1 :=
    fun s ↦ Units.ext ((hmem s.1).mp s.2).choose_spec
  exact { toFun := toS, invFun := fun s ↦ ((hmem s.1).mp s.2).choose
          left_inv := fun h ↦ hφ (by rw [hinvS, htoS])
          right_inv := fun s ↦ Subtype.ext (Leibniz3.xi_injective c hjac (by rw [htoS, hinvS]))
          map_mul' := fun h₁ h₂ ↦ Subtype.ext (Leibniz3.xi_injective c hjac (by
            rw [Subgroup.coe_mul, map_mul, htoS (h₁ * h₂), map_mul, htoS h₁, htoS h₂])) }

omit [Field F] in
/-- Semidirect product isomorphism `(A ⋊ ℤˣ) ≃* G` from an index-two subgroup `N` and involution
`τ ∉ N`. -/
noncomputable def semidirectOrderTwoMulEquiv {G A : Type*} [Group G] [Group A]
    {N : Subgroup G} (eN : A ≃* N) (τ : G) (hτ_sq : τ * τ = 1) (hτ_notin : τ ∉ N)
    (hmul : ∀ g : G, ∃ n ∈ N, n * 1 = g ∨ n * τ = g) (act : ℤˣ →* MulAut A)
    (hact_neg : ∀ a : A, (eN (act (-1) a) : G) = τ * (eN a : G) * τ⁻¹) :
    (A ⋊[act] ℤˣ) ≃* G := by
  classical
  let fg : ℤˣ →* G :=
    { toFun := fun ε ↦ if ε = 1 then 1 else τ, map_one' := by simp
      map_mul' := fun ε₁ ε₂ ↦ by
        rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
          rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> simp [hτ_sq] }
  have hfg1 : fg 1 = 1 := by simp [fg]
  have hfgm : fg (-1) = τ := by simp [fg]
  let f : (A ⋊[act] ℤˣ) →* G :=
    SemidirectProduct.lift (N.subtype.comp eN.toMonoidHom) fg fun ε ↦ MonoidHom.ext fun a ↦ by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp [fg]
      · change (eN (act (-1) a) : G) = fg (-1) * (eN a : G) * (fg (-1))⁻¹
        rw [hfgm, hact_neg]
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro ⟨a₁, ε₁⟩ ⟨a₂, ε₂⟩ heq
    have hmul_eq : (eN a₁ : G) * fg ε₁ = (eN a₂ : G) * fg ε₂ := heq
    have hε : ε₁ = ε₂ := by
      rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or ε₂ with rfl | rfl
      · rfl
      · exfalso; apply hτ_notin; rw [hfg1, hfgm, mul_one] at hmul_eq
        rw [show τ = (eN a₂ : G)⁻¹ * (eN a₁ : G) by rw [hmul_eq, inv_mul_cancel_left]]
        exact N.mul_mem (N.inv_mem (eN a₂).2) (eN a₁).2
      · exfalso; apply hτ_notin; rw [hfg1, hfgm, mul_one] at hmul_eq
        rw [show τ = (eN a₁ : G)⁻¹ * (eN a₂ : G) by rw [← hmul_eq, inv_mul_cancel_left]]
        exact N.mul_mem (N.inv_mem (eN a₁).2) (eN a₂).2
      · rfl
    subst hε; rw [eN.injective (Subtype.ext (mul_right_cancel hmul_eq))]
  · intro g; rcases hmul g with ⟨n, hn, h1 | h2⟩
    · refine ⟨⟨eN.symm ⟨n, hn⟩, 1⟩, ?_⟩
      change (eN (eN.symm ⟨n, hn⟩) : G) * fg 1 = g; rw [MulEquiv.apply_symm_apply, hfg1]; exact h1
    · refine ⟨⟨eN.symm ⟨n, hn⟩, -1⟩, ?_⟩
      change (eN (eN.symm ⟨n, hn⟩) : G) * fg (-1) = g
      rw [MulEquiv.apply_symm_apply, hfgm]; exact h2

/-! ### Automorphism group of `L₁₂` (`tab:summary`) -/

/-- Automorphism matrix `![![a, 0, 0], ![b, a², 0], ![c, a * b, a³]]` of `L₁₂` (`tab:summary`). -/
def matL12 (a b c : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![a, 0, 0], ![b, a ^ 2, 0], ![c, a * b, a ^ 3]]

/-- Determinant of `matL12 a b c` is `a ^ 6`. -/
@[simp] theorem det_matL12 (a b c : F) : (matL12 a b c).det = a ^ 6 := by
  rw [Matrix.det_fin_three]; simp only [matL12, cons3_zero, cons3_one, cons3_two]; ring

theorem matL12_mul (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    matL12 a₁ b₁ c₁ * matL12 a₂ b₂ c₂ =
      matL12 (a₁ * a₂) (b₁ * a₂ + a₁ ^ 2 * b₂) (c₁ * a₂ + a₁ * b₁ * b₂ + a₁ ^ 3 * c₂) := by
  apply mat3_eq_of_entries <;> rw [mat3_mul_apply] <;>
    simp only [matL12, cons3_zero, cons3_one, cons3_two] <;> ring

private theorem cL12_eval (i j k : Fin 3) :
    cL12 F i j k = if i.val = 0 ∧ j.val = 0 ∧ k.val = 1 then 1
      else if i.val = 0 ∧ j.val = 1 ∧ k.val = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private theorem cL12_left_zero (i j k : Fin 3) (hi : i ≠ 0) : cL12 F i j k = 0 := by
  simp [cL12_eval, hi]

/-- Exact matrix characterization of `Ξ(Aut(L₁₂))` (`tab:summary`): matrices
`![![a, 0, 0], ![b, a², 0], ![c, a * b, a³]]` with `a ≠ 0` and `b, c : F`. -/
theorem xi_L12_mem_iff (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L12 F) (L12 F),
      (Leibniz3.xi (cL12 F) (hjacL12 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      ∃ a b c : F, a ≠ 0 ∧ M = matL12 a b c := by
  rw [Leibniz3.xi_mem_iff]
  constructor
  · rintro ⟨hdet, hlie⟩
    obtain ⟨h01, h02⟩ := top_row_zeros_of_leftCenter cL12_left_zero rfl hdet hlie
    have h00_ne : M 0 0 ≠ 0 := fun h00 ↦ hdet (by rw [Matrix.det_fin_three]; simp [h00, h01, h02])
    have h00_1 := xi_bracket_entry hlie 0 0 1; have h00_2 := xi_bracket_entry hlie 0 0 2
    have h01_2 := xi_bracket_entry hlie 0 1 2; have h02_2 := xi_bracket_entry hlie 0 2 2
    simp only [Fin.sum_univ_three, cL12_eval, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceEqDiff, and_self, and_true, and_false, false_and, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h00_1 h00_2 h01_2 h02_2
    have h12 : M 1 2 = 0 := (mul_eq_zero.mp h02_2).resolve_left h00_ne
    have h11 : M 1 1 = M 0 0 ^ 2 := by linear_combination -h00_1
    have h21 : M 2 1 = M 0 0 * M 1 0 := by linear_combination -h00_2
    have h22 : M 2 2 = M 0 0 ^ 3 := by linear_combination -h01_2 + M 0 0 * h11
    refine ⟨M 0 0, M 1 0, M 2 0, h00_ne, ?_⟩
    apply mat3_eq_of_entries <;>
      simp only [matL12, cons3_zero, cons3_one, cons3_two, h01, h02, h11, h12, h21, h22]
  · rintro ⟨a, b, c, ha, rfl⟩
    refine ⟨by simp [ha], lie_of_leftCenter_cols cL12_left_zero rfl rfl fun j m ↦ ?_⟩
    fin_cases j <;> fin_cases m <;> simp [Fin.sum_univ_three, cL12_eval, matL12] <;> ring

theorem xi_inv_eq_of_mul_eq_one {c : Fin 3 → Fin 3 → Fin 3 → F}
    {hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m}
    (f : @LeibnizEquiv F (Leibniz3 F c) (Leibniz3 F c) _
      (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac)
      (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac))
    {A C : Matrix (Fin 3) (Fin 3) F}
    (hf : (Leibniz3.xi c hjac f : Matrix.GeneralLinearGroup (Fin 3) F).val = A)
    (hAC : A * C = 1) :
    (Leibniz3.xi c hjac f⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F).val = C := by
  have hBA : (Leibniz3.xi c hjac f⁻¹).val * A = 1 := by
    rw [← hf, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  rw [← Matrix.mul_one (Leibniz3.xi c hjac f⁻¹).val, ← hAC, ← Matrix.mul_assoc, hBA,
    Matrix.one_mul]

variable (F) in
/-- The normal unipotent subgroup `N₁₂ ≤ Aut(L₁₂)` consisting of automorphisms with `a = 1`. -/
def autL12NormalSubgroup : Subgroup (LeibnizEquiv F (L12 F) (L12 F)) where
  carrier := {f | ∃ b c : F,
    (Leibniz3.xi (cL12 F) (hjacL12 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val =
      matL12 1 b c}
  one_mem' := ⟨0, 0, by
    rw [map_one, Units.val_one]; apply mat3_eq_of_entries <;> simp [matL12, cons3_two]⟩
  mul_mem' {f g} := fun ⟨b₁, c₁, hf⟩ ⟨b₂, c₂, hg⟩ ↦
    ⟨b₁ + b₂, c₁ + b₁ * b₂ + c₂, by
      rw [map_mul, Units.val_mul, hf, hg, matL12_mul]; simp [add_assoc]⟩
  inv_mem' {f} := fun ⟨b, c, hf⟩ ↦ ⟨-b, b ^ 2 - c, xi_inv_eq_of_mul_eq_one f hf (by
    rw [matL12_mul]; apply mat3_eq_of_entries <;> simp [matL12, cons3_two]; ring)⟩

variable (F) in
/-- The diagonal complement `D₁₂ ≤ Aut(L₁₂)` consisting of automorphisms with `b = c = 0`. -/
def autL12DiagSubgroup : Subgroup (LeibnizEquiv F (L12 F) (L12 F)) where
  carrier := {f | ∃ a : F, a ≠ 0 ∧
    (Leibniz3.xi (cL12 F) (hjacL12 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val =
      matL12 a 0 0}
  one_mem' := ⟨1, one_ne_zero, by
    rw [map_one, Units.val_one]; apply mat3_eq_of_entries <;> simp [matL12, cons3_two]⟩
  mul_mem' {f g} := fun ⟨a₁, ha₁, hf⟩ ⟨a₂, ha₂, hg⟩ ↦
    ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, by rw [map_mul, Units.val_mul, hf, hg, matL12_mul]; simp⟩
  inv_mem' {f} := fun ⟨a, ha, hf⟩ ↦ ⟨a⁻¹, inv_ne_zero ha, xi_inv_eq_of_mul_eq_one f hf (by
    rw [matL12_mul]; apply mat3_eq_of_entries <;> simp [matL12, cons3_two, mul_inv_cancel₀ ha])⟩

/-- `autL12NormalSubgroup F` is a normal subgroup of `Aut(L₁₂)`. -/
theorem autL12NormalSubgroup_normal : (autL12NormalSubgroup F).Normal where
  conj_mem := by
    rintro f ⟨b, c, hf⟩ g
    obtain ⟨a, d, e, _, hg⟩ :=
      (xi_L12_mem_iff (Leibniz3.xi (cL12 F) (hjacL12 F) g).val).mp ⟨g, rfl⟩
    obtain ⟨a', d', e', _, hginv⟩ :=
      (xi_L12_mem_iff (Leibniz3.xi (cL12 F) (hjacL12 F) g⁻¹).val).mp ⟨g⁻¹, rfl⟩
    have hgg : (Leibniz3.xi (cL12 F) (hjacL12 F) g).val *
        (Leibniz3.xi (cL12 F) (hjacL12 F) g⁻¹).val = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    rw [hg, hginv, matL12_mul] at hgg
    have haa' : a * a' = 1 := by
      simpa [matL12, cons3_zero] using congr_fun (congr_fun hgg 0) 0
    refine ⟨(d * 1 + a ^ 2 * b) * a' + a ^ 2 * d',
      (e * 1 + a * d * b + a ^ 3 * c) * a' + (a * 1) * (d * 1 + a ^ 2 * b) * d' +
        (a * 1) ^ 3 * e', ?_⟩
    change (Leibniz3.xi (cL12 F) (hjacL12 F) (g * f * g⁻¹)).val = _
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hg, hf, hginv, matL12_mul, matL12_mul]
    congr 1
    · calc a * 1 * a' = a * a' := by ring
        _ = 1 := haa'
    · ring

/-- Isomorphism `Fˣ ≃* autL12DiagSubgroup F` sending `u ↦ diag(u, u², u³)`. -/
noncomputable def autL12DiagMulEquiv : Fˣ ≃* autL12DiagSubgroup F := by
  let φ : Fˣ →* Matrix.GeneralLinearGroup (Fin 3) F :=
    { toFun := fun u ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero (matL12 (u : F) 0 0) (by simp)
      map_one' := Units.ext (by
        change matL12 ((1 : Fˣ) : F) 0 0 = 1
        apply mat3_eq_of_entries <;> simp [matL12, cons3_two])
      map_mul' := fun u v ↦ Units.ext (by
        change matL12 ((u * v : Fˣ) : F) 0 0 = matL12 (u : F) 0 0 * matL12 (v : F) 0 0
        rw [matL12_mul]; simp) }
  have hφ_val : ∀ u : Fˣ, (φ u).val = matL12 (u : F) 0 0 := fun _ ↦ rfl
  have hφ : Function.Injective φ := fun u v huv ↦ Units.ext (by
    have hm : (φ u).val = (φ v).val := congrArg Units.val huv
    rw [hφ_val, hφ_val] at hm
    exact congr_fun (congr_fun hm 0) 0)
  refine mulEquivSubgroupOfXi (hjacL12 F) (autL12DiagSubgroup F) φ hφ
    (fun f ↦ ⟨fun ⟨a, ha, hf⟩ ↦ ⟨Units.mk0 a ha, by rw [hφ_val, hf]; rfl⟩,
      fun ⟨u, hu⟩ ↦ ⟨(u : F), u.ne_zero, hu.symm⟩⟩)
    (fun u ↦ (xi_L12_mem_iff (φ u).val).mpr ⟨(u : F), 0, 0, u.ne_zero, hφ_val u⟩)

/-- Semidirect product decomposition `N₁₂ ⋊ Fˣ ≃* Aut(L₁₂)`. -/
noncomputable def autL12SemidirectMulEquiv :
    ((autL12NormalSubgroup F) ⋊[transportedConjAct autL12NormalSubgroup_normal
      (MulEquiv.refl _) autL12DiagMulEquiv] Fˣ) ≃*
      LeibnizEquiv F (L12 F) (L12 F) := by
  refine semidirectMulEquivOfEquiv autL12NormalSubgroup_normal ?_ ?_
    (MulEquiv.refl _) autL12DiagMulEquiv
  · rw [Subgroup.disjoint_def]
    rintro f ⟨b, c, hfN⟩ ⟨a, _, hfD⟩; rw [hfN] at hfD
    have hb : b = 0 := by simpa [matL12, cons3_zero, cons3_one] using congr_fun (congr_fun hfD 1) 0
    have hc : c = 0 := by simpa [matL12, cons3_zero, cons3_two] using congr_fun (congr_fun hfD 2) 0
    apply Leibniz3.xi_injective (cL12 F) (hjacL12 F); apply Units.ext
    rw [hfN, hb, hc, map_one, Units.val_one]
    apply mat3_eq_of_entries <;> simp [matL12, cons3_two]
  · intro f
    obtain ⟨a, b, c, ha, hf⟩ :=
      (xi_L12_mem_iff (Leibniz3.xi (cL12 F) (hjacL12 F) f).val).mp ⟨f, rfl⟩
    obtain ⟨n, hn⟩ := (xi_L12_mem_iff (matL12 1 (b * a⁻¹) (c * a⁻¹))).mpr
      ⟨1, b * a⁻¹, c * a⁻¹, one_ne_zero, rfl⟩
    obtain ⟨d, hd⟩ := (xi_L12_mem_iff (matL12 a 0 0)).mpr ⟨a, 0, 0, ha, rfl⟩
    refine ⟨n, ⟨b * a⁻¹, c * a⁻¹, hn⟩, d, ⟨a, ha, hd⟩, ?_⟩
    apply Leibniz3.xi_injective (cL12 F) (hjacL12 F); apply Units.ext
    rw [map_mul, Units.val_mul, hn, hd, hf, matL12_mul]; congr 1 <;> field_simp <;> ring

/-! ### Automorphism group of `L₁₃` (`tab:summary`) -/

/-- Automorphism matrix `![![1, 0, 0], ![b, 1 + b, 0], ![c, b, 1]]` of `L₁₃` (`tab:summary`). -/
def matL13 (b c : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![1, 0, 0], ![b, 1 + b, 0], ![c, b, 1]]

/-- Determinant of `matL13 b c` is `1 + b`. -/
@[simp] theorem det_matL13 (b c : F) : (matL13 b c).det = 1 + b := by
  rw [Matrix.det_fin_three]; simp only [matL13, cons3_zero, cons3_one, cons3_two]; ring

private theorem matL13_mul (b₁ c₁ b₂ c₂ : F) :
    matL13 b₁ c₁ * matL13 b₂ c₂ = matL13 (b₁ + (1 + b₁) * b₂) (c₁ + b₁ * b₂ + c₂) := by
  apply mat3_eq_of_entries <;> rw [mat3_mul_apply] <;>
    simp only [matL13, cons3_zero, cons3_one, cons3_two] <;> ring

private theorem cL13_eval (i j k : Fin 3) :
    cL13 F i j k = if i.val = 0 ∧ j.val = 0 ∧ k.val = 1 then 1
      else if i.val = 0 ∧ j.val = 1 ∧ k.val = 1 then 1
      else if i.val = 0 ∧ j.val = 1 ∧ k.val = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private theorem cL13_left_zero (i j k : Fin 3) (hi : i ≠ 0) : cL13 F i j k = 0 := by
  simp [cL13_eval, hi]

/-- Exact matrix characterization of `Ξ(Aut(L₁₃))` (`tab:summary`): matrices
`![![1, 0, 0], ![b, 1 + b, 0], ![c, b, 1]]` with `1 + b ≠ 0` and `c : F`. -/
theorem xi_L13_mem_iff (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L13 F) (L13 F),
      (Leibniz3.xi (cL13 F) (hjacL13 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      ∃ b c : F, 1 + b ≠ 0 ∧ M = matL13 b c := by
  rw [Leibniz3.xi_mem_iff]
  constructor
  · rintro ⟨hdet, hlie⟩
    obtain ⟨h01, h02⟩ := top_row_zeros_of_leftCenter cL13_left_zero rfl hdet hlie
    have h00_1 := xi_bracket_entry hlie 0 0 1; have h00_2 := xi_bracket_entry hlie 0 0 2
    have h01_1 := xi_bracket_entry hlie 0 1 1; have h01_2 := xi_bracket_entry hlie 0 1 2
    have h02_1 := xi_bracket_entry hlie 0 2 1
    simp only [Fin.sum_univ_three, cL13_eval, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceEqDiff, and_self, and_true, and_false, false_and, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h00_1 h00_2 h01_1 h01_2 h02_1
    simp only [h01, h02, mul_zero, zero_add] at h00_1 h00_2 h01_1 h01_2 h02_1
    have hdet' : M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) ≠ 0 := by
      rw [Matrix.det_fin_three, h01, h02] at hdet; convert hdet using 1; ring
    have h00_ne : M 0 0 ≠ 0 := left_ne_zero_of_mul hdet'
    have h12 : M 1 2 = 0 := (mul_eq_zero.mp h02_1).resolve_left h00_ne
    rw [h12, add_zero] at h01_1
    have h11_ne : M 1 1 ≠ 0 := fun h11 ↦ hdet' (by simp [h11, h12])
    have h00 : M 0 0 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination h01_1 : (M 0 0 - 1) * M 1 1 = 0)).resolve_right h11_ne)
    rw [h00] at h00_1 h00_2 h01_2
    have h11 : M 1 1 = 1 + M 1 0 := by linear_combination -h00_1
    have h21 : M 2 1 = M 1 0 := by linear_combination -h00_2
    have h22 : M 2 2 = 1 := by linear_combination -h01_2 + h11 - h21
    refine ⟨M 1 0, M 2 0, h11 ▸ h11_ne, ?_⟩
    apply mat3_eq_of_entries <;>
      simp only [matL13, cons3_zero, cons3_one, cons3_two, h00, h01, h02, h11, h12, h21, h22]
  · rintro ⟨b, c, hb, rfl⟩
    refine ⟨by simp [hb], lie_of_leftCenter_cols cL13_left_zero rfl rfl fun j m ↦ ?_⟩
    fin_cases j <;> fin_cases m <;> simp [Fin.sum_univ_three, cL13_eval, matL13, add_comm]

/-- Direct product isomorphism `Multiplicative F × Fˣ ≃* Aut(L₁₃)` (`tab:summary`). -/
noncomputable def autL13MulEquiv :
    (Multiplicative F × Fˣ) ≃* LeibnizEquiv F (L13 F) (L13 F) := by
  let φ : (Multiplicative F × Fˣ) →* Matrix.GeneralLinearGroup (Fin 3) F :=
    { toFun := fun p ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero
        (matL13 ((p.2 : F) - 1) (Multiplicative.toAdd p.1 + ((p.2 : F) - 1))) (by simp)
      map_one' := Units.ext (by
        change matL13 ((1 : F) - 1)
          (Multiplicative.toAdd (1 : Multiplicative F) + ((1 : F) - 1)) = 1
        apply mat3_eq_of_entries <;> simp [matL13, cons3_two])
      map_mul' := fun p q ↦ Units.ext (by
        change matL13 (((p.2 * q.2 : Fˣ) : F) - 1)
            (Multiplicative.toAdd (p.1 * q.1) + (((p.2 * q.2 : Fˣ) : F) - 1)) =
          matL13 ((p.2 : F) - 1) (Multiplicative.toAdd p.1 + ((p.2 : F) - 1)) *
            matL13 ((q.2 : F) - 1) (Multiplicative.toAdd q.1 + ((q.2 : F) - 1))
        rw [matL13_mul]; congr 1
        · simp only [Units.val_mul]; ring
        · simp only [Units.val_mul, toAdd_mul]; ring) }
  have hφ_val : ∀ p : Multiplicative F × Fˣ,
      (φ p).val = matL13 ((p.2 : F) - 1) (Multiplicative.toAdd p.1 + ((p.2 : F) - 1)) :=
    fun _ ↦ rfl
  have hφ : Function.Injective φ := fun p q hpq ↦ by
    have hm : (φ p).val = (φ q).val := congrArg Units.val hpq
    rw [hφ_val, hφ_val] at hm
    have h11 : 1 + ((p.2 : F) - 1) = 1 + ((q.2 : F) - 1) := congr_fun (congr_fun hm 1) 1
    have h20 : Multiplicative.toAdd p.1 + ((p.2 : F) - 1) =
        Multiplicative.toAdd q.1 + ((q.2 : F) - 1) := congr_fun (congr_fun hm 2) 0
    have hu : p.2 = q.2 := Units.ext (by linear_combination h11)
    have hc : Multiplicative.toAdd p.1 = Multiplicative.toAdd q.1 := by
      rw [hu] at h20; linear_combination h20
    exact Prod.ext (Multiplicative.toAdd.injective hc) hu
  refine mulEquivOfXi (hjacL13 F) φ hφ fun M ↦ ?_
  rw [xi_L13_mem_iff]
  exact ⟨fun ⟨b, c, hb, h⟩ ↦ ⟨(Multiplicative.ofAdd (c - b), Units.mk0 (1 + b) hb), by
      rw [hφ_val, h]; apply mat3_eq_of_entries <;>
        simp only [Units.val_mk0, toAdd_ofAdd, matL13, cons3_zero, cons3_one, cons3_two] <;> ring⟩,
    fun ⟨⟨c, u⟩, h⟩ ↦ ⟨(u : F) - 1, Multiplicative.toAdd c + ((u : F) - 1), by simp,
      h.symm.trans (hφ_val (c, u))⟩⟩

/-! ### Automorphism group of `L₁₄(ρ)` (`thm:L14`) -/

/-- Automorphism matrix `![![1, 0, 0], ![u - 1, u, s], ![v, v, t]]` of `L₁₄(1)` (`thm:L14`). -/
def matL14One (u s v t : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![1, 0, 0], ![u - 1, u, s], ![v, v, t]]

/-- Determinant of `matL14One u s v t` is `u * t - v * s`. -/
@[simp] theorem det_matL14One (u s v t : F) : (matL14One u s v t).det = u * t - v * s := by
  rw [Matrix.det_fin_three]; simp only [matL14One, cons3_zero, cons3_one, cons3_two]; ring

private theorem matL14One_mul (u₁ s₁ v₁ t₁ u₂ s₂ v₂ t₂ : F) :
    matL14One u₁ s₁ v₁ t₁ * matL14One u₂ s₂ v₂ t₂ =
      matL14One (u₁ * u₂ + s₁ * v₂) (u₁ * s₂ + s₁ * t₂)
        (v₁ * u₂ + t₁ * v₂) (v₁ * s₂ + t₁ * t₂) := by
  apply mat3_eq_of_entries <;> rw [mat3_mul_apply] <;>
    simp only [matL14One, cons3_zero, cons3_one, cons3_two] <;> ring

private theorem cL14_eval (ρ : F) (i j k : Fin 3) :
    cL14 ρ i j k = if i.val = 0 ∧ j.val = 0 ∧ k.val = 1 then 1
      else if i.val = 0 ∧ j.val = 1 ∧ k.val = 1 then 1
      else if i.val = 0 ∧ j.val = 2 ∧ k.val = 2 then ρ else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private theorem cL14_left_zero (ρ : F) (i j k : Fin 3) (hi : i ≠ 0) : cL14 ρ i j k = 0 := by
  simp [cL14_eval, hi]

/-- Exact matrix characterization of `Ξ(Aut(L₁₄(1)))` (`thm:L14`, equation `(eq:AutL14one)`):
matrices `![![1, 0, 0], ![u - 1, u, s], ![v, v, t]]` with `u * t - v * s ≠ 0`. -/
theorem xi_L14_one_mem_iff (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L14 F 1) (L14 F 1),
      (Leibniz3.xi (cL14 (1 : F)) (hjacL14 1) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      ∃ u s v t : F, u * t - v * s ≠ 0 ∧ M = matL14One u s v t := by
  rw [Leibniz3.xi_mem_iff]
  constructor
  · rintro ⟨hdet, hlie⟩
    obtain ⟨h01, h02⟩ := top_row_zeros_of_leftCenter (cL14_left_zero 1) rfl hdet hlie
    have h00_1 := xi_bracket_entry hlie 0 0 1; have h00_2 := xi_bracket_entry hlie 0 0 2
    have h01_1 := xi_bracket_entry hlie 0 1 1; have h01_2 := xi_bracket_entry hlie 0 1 2
    simp only [Fin.sum_univ_three, cL14_eval, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceEqDiff, and_self, and_true, and_false, false_and, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h00_1 h00_2 h01_1 h01_2
    simp only [h01, mul_zero, zero_add] at h00_1 h00_2 h01_1 h01_2
    have hdet' : M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) ≠ 0 := by
      rw [Matrix.det_fin_three, h01, h02] at hdet; convert hdet using 1; ring
    have hsub : M 1 1 * M 2 2 - M 1 2 * M 2 1 ≠ 0 := right_ne_zero_of_mul hdet'
    have hcol1_ne : M 1 1 ≠ 0 ∨ M 2 1 ≠ 0 := by
      by_contra h; push Not at h; exact hsub (by simp [h.1, h.2])
    have h00 : M 0 0 = 1 := by
      rcases hcol1_ne with h11 | h21
      · exact sub_eq_zero.mp ((mul_eq_zero.mp
          (by linear_combination h01_1 : (M 0 0 - 1) * M 1 1 = 0)).resolve_right h11)
      · exact sub_eq_zero.mp ((mul_eq_zero.mp
          (by linear_combination h01_2 : (M 0 0 - 1) * M 2 1 = 0)).resolve_right h21)
    rw [h00] at h00_1 h00_2; simp only [one_mul] at h00_1 h00_2
    have h10 : M 1 0 = M 1 1 - 1 := by linear_combination h00_1
    have h20 : M 2 0 = M 2 1 := by linear_combination h00_2
    refine ⟨M 1 1, M 1 2, M 2 1, M 2 2, by convert hsub using 2; ring, ?_⟩
    apply mat3_eq_of_entries <;>
      simp only [matL14One, cons3_zero, cons3_one, cons3_two, h00, h01, h02, h10, h20]
  · rintro ⟨u, s, v, t, hdet, rfl⟩
    refine ⟨by simp [hdet], lie_of_leftCenter_cols (cL14_left_zero 1) rfl rfl fun j m ↦ ?_⟩
    fin_cases j <;> fin_cases m <;> simp [Fin.sum_univ_three, cL14_eval, matL14One, add_comm]

/-- Group isomorphism `GL₂(F) ≃* Aut(L₁₄(1))` (`thm:L14`). -/
noncomputable def autL14OneMulEquiv :
    Matrix.GeneralLinearGroup (Fin 2) F ≃* LeibnizEquiv F (L14 F 1) (L14 F 1) := by
  have hdet2 : ∀ A : Matrix.GeneralLinearGroup (Fin 2) F,
      A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 ≠ 0 := fun A ↦ by
    rw [← Matrix.det_fin_two]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit)
  let φ : Matrix.GeneralLinearGroup (Fin 2) F →* Matrix.GeneralLinearGroup (Fin 3) F :=
    { toFun := fun A ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero
        (matL14One (A.val 0 0) (A.val 0 1) (A.val 1 0) (A.val 1 1))
        (by rw [det_matL14One]; simpa [mul_comm] using hdet2 A)
      map_one' := Units.ext (by
        change matL14One ((1 : Matrix (Fin 2) (Fin 2) F) 0 0)
            ((1 : Matrix (Fin 2) (Fin 2) F) 0 1) ((1 : Matrix (Fin 2) (Fin 2) F) 1 0)
            ((1 : Matrix (Fin 2) (Fin 2) F) 1 1) = 1
        apply mat3_eq_of_entries <;> simp [matL14One, cons3_two])
      map_mul' := fun A B ↦ Units.ext (by
        change matL14One ((A.val * B.val) 0 0) ((A.val * B.val) 0 1)
            ((A.val * B.val) 1 0) ((A.val * B.val) 1 1) =
          matL14One (A.val 0 0) (A.val 0 1) (A.val 1 0) (A.val 1 1) *
            matL14One (B.val 0 0) (B.val 0 1) (B.val 1 0) (B.val 1 1)
        rw [matL14One_mul]; simp [Matrix.mul_apply, Fin.sum_univ_two]) }
  have hφ_val : ∀ A : Matrix.GeneralLinearGroup (Fin 2) F,
      (φ A).val = matL14One (A.val 0 0) (A.val 0 1) (A.val 1 0) (A.val 1 1) := fun _ ↦ rfl
  have hφ : Function.Injective φ := fun A B hAB ↦ Units.ext (by
    have hm : (φ A).val = (φ B).val := congrArg Units.val hAB
    rw [hφ_val, hφ_val] at hm
    ext i j; fin_cases i <;> fin_cases j
    · simpa [matL14One, cons3_one] using congr_fun (congr_fun hm 1) 1
    · simpa [matL14One, cons3_one, cons3_two] using congr_fun (congr_fun hm 1) 2
    · simpa [matL14One, cons3_one, cons3_two] using congr_fun (congr_fun hm 2) 1
    · simpa [matL14One, cons3_two] using congr_fun (congr_fun hm 2) 2)
  refine mulEquivOfXi (hjacL14 1) φ hφ fun M ↦ ?_
  rw [xi_L14_one_mem_iff]
  constructor
  · rintro ⟨u, s, v, t, hdet, rfl⟩
    let B : Matrix (Fin 2) (Fin 2) F := ![![u, s], ![v, t]]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero B
      (by rw [Matrix.det_fin_two]; simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one]
          convert hdet using 1; ring),
      by rw [hφ_val]; rfl⟩
  · rintro ⟨A, rfl⟩
    exact ⟨A.val 0 0, A.val 0 1, A.val 1 0, A.val 1 1,
      by simpa [mul_comm] using hdet2 A, rfl⟩

/-- Generic automorphism matrix `![![1, 0, 0], ![u - 1, u, 0], ![0, 0, t]]` of `L₁₄(ρ)`
(`thm:L14`, equation `(eq:AutL14generic)`). -/
def matL14Generic (u t : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![1, 0, 0], ![u - 1, u, 0], ![0, 0, t]]

/-- Determinant of `matL14Generic u t` is `u * t`. -/
@[simp] theorem det_matL14Generic (u t : F) : (matL14Generic u t).det = u * t := by
  rw [Matrix.det_fin_three]; simp only [matL14Generic, cons3_zero, cons3_one, cons3_two]; ring

private theorem matL14Generic_mul (u₁ t₁ u₂ t₂ : F) :
    matL14Generic u₁ t₁ * matL14Generic u₂ t₂ = matL14Generic (u₁ * u₂) (t₁ * t₂) := by
  apply mat3_eq_of_entries <;> rw [mat3_mul_apply] <;>
    simp only [matL14Generic, cons3_zero, cons3_one, cons3_two] <;> ring

private theorem xi_L14_equations {ρ : F} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    {M : Matrix (Fin 3) (Fin 3) F} (hdet : M.det ≠ 0)
    (hlie : ∀ i j : Fin 3,
      ⁅(⟨M.col i⟩ : Leibniz3 F (cL14 ρ)), (⟨M.col j⟩ : Leibniz3 F (cL14 ρ))⁆ =
        Leibniz3.mk (Matrix.mulVec M (fun k ↦ cL14 ρ i j k))) :
    (∃ u t : F, u ≠ 0 ∧ t ≠ 0 ∧ M = matL14Generic u t) ∨
      ((2 : F) ≠ 0 ∧ ρ = -1 ∧ ∃ s y : F, s ≠ 0 ∧ y ≠ 0 ∧
        M = ![![-1, 0, 0], ![1, 0, s], ![y, y, 0]]) := by
  obtain ⟨h01, h02⟩ := top_row_zeros_of_leftCenter (cL14_left_zero ρ) rfl hdet hlie
  have h00_1 := xi_bracket_entry hlie 0 0 1; have h00_2 := xi_bracket_entry hlie 0 0 2
  have h01_1 := xi_bracket_entry hlie 0 1 1; have h01_2 := xi_bracket_entry hlie 0 1 2
  have h02_1 := xi_bracket_entry hlie 0 2 1; have h02_2 := xi_bracket_entry hlie 0 2 2
  simp only [Fin.sum_univ_three, cL14_eval, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.reduceEqDiff, and_self, and_true, and_false, false_and, ↓reduceIte, mul_one, mul_zero,
    add_zero, zero_add] at h00_1 h00_2 h01_1 h01_2 h02_1 h02_2
  simp only [h01, h02, mul_zero, zero_add] at h00_1 h00_2 h01_1 h01_2 h02_1 h02_2
  have hdet' : M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) ≠ 0 := by
    rw [Matrix.det_fin_three, h01, h02] at hdet; convert hdet using 1; ring
  have eq1a : M 1 1 = M 0 0 ^ 2 + M 0 0 * M 1 0 := by linear_combination -h00_1
  have eq1b : M 2 1 = M 0 0 * ρ * M 2 0 := by linear_combination -h00_2
  have eq2a : (1 - M 0 0) * M 1 1 = 0 := by linear_combination -h01_1
  have eq2b : (1 - M 0 0 * ρ) * M 2 1 = 0 := by linear_combination -h01_2
  have eq3a : (ρ - M 0 0) * M 1 2 = 0 := by linear_combination -h02_1
  have eq3b : (1 - M 0 0) * ρ * M 2 2 = 0 := by linear_combination -h02_2
  by_cases h00 : M 0 0 = 1
  · left
    have h21 : M 2 1 = 0 := (mul_eq_zero.mp
      (by simpa [h00] using eq2b : (1 - ρ) * M 2 1 = 0)).resolve_left (sub_ne_zero.mpr hρ1.symm)
    have h12 : M 1 2 = 0 := (mul_eq_zero.mp
      (by simpa [h00] using eq3a : (ρ - 1) * M 1 2 = 0)).resolve_left (sub_ne_zero.mpr hρ1)
    have h10 : M 1 0 = M 1 1 - 1 := by
      have h : M 1 1 = 1 + M 1 0 := by simpa [h00] using eq1a
      linear_combination -h
    have h20 : M 2 0 = 0 :=
      (mul_eq_zero.mp (by simpa [h00, h21] using eq1b : ρ * M 2 0 = 0)).resolve_left hρ0
    have hsub : M 1 1 * M 2 2 ≠ 0 := by simpa [h00, h12, h21] using hdet'
    refine ⟨M 1 1, M 2 2, left_ne_zero_of_mul hsub, right_ne_zero_of_mul hsub, ?_⟩
    apply mat3_eq_of_entries <;>
      simp only [matL14Generic, cons3_zero, cons3_one, cons3_two, h00, h01, h02, h10, h12, h20, h21]
  · right
    have h10_ne : 1 - M 0 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h00)
    have h11 : M 1 1 = 0 := (mul_eq_zero.mp eq2a).resolve_left h10_ne
    have h22 : M 2 2 = 0 := (mul_eq_zero.mp eq3b).resolve_left (mul_ne_zero h10_ne hρ0)
    have hsub : -(M 1 2 * M 2 1) ≠ 0 := by simpa [h11, h22] using right_ne_zero_of_mul hdet'
    have h12_ne : M 1 2 ≠ 0 := left_ne_zero_of_mul (neg_ne_zero.mp hsub)
    have h21_ne : M 2 1 ≠ 0 := right_ne_zero_of_mul (neg_ne_zero.mp hsub)
    have h00_eq_rho : M 0 0 = ρ :=
      (sub_eq_zero.mp ((mul_eq_zero.mp eq3a).resolve_right h12_ne)).symm
    have hrho_sq : ρ ^ 2 = 1 := by
      have h' := (mul_eq_zero.mp eq2b).resolve_right h21_ne
      rw [h00_eq_rho] at h'; linear_combination -h'
    have hrho_minus : ρ = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
      (by linear_combination hrho_sq : (ρ - 1) * (ρ + 1) = 0)).resolve_left (sub_ne_zero.mpr hρ1))
    have hchar : (2 : F) ≠ 0 := fun h2 ↦ hρ1 (by linear_combination hrho_minus - h2)
    have h00_minus : M 0 0 = -1 := h00_eq_rho.trans hrho_minus
    have h10 : M 1 0 = 1 := by
      have h : (0 : F) = (-1) ^ 2 + (-1) * M 1 0 := by simpa [h11, h00_minus] using eq1a
      linear_combination h
    have h20 : M 2 0 = M 2 1 := by
      have h : M 2 1 = (-1) * (-1) * M 2 0 := by simpa [h00_minus, hrho_minus] using eq1b
      linear_combination -h
    refine ⟨hchar, hrho_minus, M 1 2, M 2 1, h12_ne, h21_ne, ?_⟩
    apply mat3_eq_of_entries <;>
      simp only [cons3_zero, cons3_one, cons3_two, h00_minus, h01, h02, h10, h11, h20, h22]

/-- Exact matrix characterization of `Ξ(Aut(L₁₄(ρ)))` when `ρ ≠ 1` and `char F = 2 ∨ ρ ≠ -1`
(`thm:L14`, equation `(eq:AutL14generic)`). -/
theorem xi_L14_generic_mem_iff {ρ : F} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hchar : (2 : F) = 0 ∨ ρ ≠ -1) (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L14 F ρ) (L14 F ρ),
      (Leibniz3.xi (cL14 ρ) (hjacL14 ρ) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      ∃ u t : F, u ≠ 0 ∧ t ≠ 0 ∧ M = matL14Generic u t := by
  rw [Leibniz3.xi_mem_iff]
  refine ⟨fun ⟨hdet, hlie⟩ ↦ (xi_L14_equations hρ0 hρ1 hdet hlie).resolve_right
      fun ⟨h2, hrho, _⟩ ↦ hchar.elim (fun h2' ↦ h2 h2') (fun hrho' ↦ hrho' hrho), ?_⟩
  rintro ⟨u, t, hu, ht, rfl⟩
  refine ⟨by simp [hu, ht], lie_of_leftCenter_cols (cL14_left_zero ρ) rfl rfl fun j m ↦ ?_⟩
  fin_cases j <;> fin_cases m <;> simp [Fin.sum_univ_three, cL14_eval, matL14Generic]

/-- Diagonal embedding `(Fˣ × Fˣ) →* GL 3 F` realizing generic `Aut(L₁₄(ρ))` matrices. -/
noncomputable def diagUnitsHomGL :
    (Fˣ × Fˣ) →* Matrix.GeneralLinearGroup (Fin 3) F where
  toFun p := Matrix.GeneralLinearGroup.mkOfDetNeZero (matL14Generic (p.1 : F) (p.2 : F)) (by simp)
  map_one' := Units.ext (by
    change matL14Generic ((1 : Fˣ) : F) ((1 : Fˣ) : F) = 1
    apply mat3_eq_of_entries <;> simp [matL14Generic])
  map_mul' p q := Units.ext (by
    change matL14Generic ((p.1 * q.1 : Fˣ) : F) ((p.2 * q.2 : Fˣ) : F) =
      matL14Generic (p.1 : F) (p.2 : F) * matL14Generic (q.1 : F) (q.2 : F)
    rw [matL14Generic_mul]; simp)

theorem diagUnitsHomGL_injective : Function.Injective (diagUnitsHomGL (F := F)) := by
  intro p q hpq
  have hm : (diagUnitsHomGL p).val = (diagUnitsHomGL q).val := congrArg Units.val hpq
  have h11 := congr_fun (congr_fun hm 1) 1; have h22 := congr_fun (congr_fun hm 2) 2
  simp only [diagUnitsHomGL, matL14Generic] at h11 h22
  exact Prod.ext (Units.ext h11) (Units.ext h22)

/-- Group isomorphism `Fˣ × Fˣ ≃* Aut(L₁₄(ρ))` when `ρ ≠ 1` and `char F = 2 ∨ ρ ≠ -1`
(`thm:L14`). -/
noncomputable def autL14GenericMulEquiv {ρ : F} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hchar : (2 : F) = 0 ∨ ρ ≠ -1) :
    (Fˣ × Fˣ) ≃* LeibnizEquiv F (L14 F ρ) (L14 F ρ) := by
  refine mulEquivOfXi (hjacL14 ρ) diagUnitsHomGL diagUnitsHomGL_injective fun M ↦ ?_
  rw [xi_L14_generic_mem_iff hρ0 hρ1 hchar]
  exact ⟨fun ⟨u, t, hu, ht, h⟩ ↦ ⟨(Units.mk0 u hu, Units.mk0 t ht), h.symm⟩,
    fun ⟨⟨u, t⟩, h⟩ ↦ ⟨(u : F), (t : F), u.ne_zero, t.ne_zero, h.symm⟩⟩

/-- Exceptional automorphism matrix `![![-1, 0, 0], ![1, 0, s], ![y, y, 0]]` of `L₁₄(-1)`
(`thm:L14`, equation `(eq:AutL14minus)`). -/
def matL14Minus (s y : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![-1, 0, 0], ![1, 0, s], ![y, y, 0]]

/-- Determinant of `matL14Minus s y` is `s * y`. -/
@[simp] theorem det_matL14Minus (s y : F) : (matL14Minus s y).det = s * y := by
  rw [Matrix.det_fin_three]; simp only [matL14Minus, cons3_zero, cons3_one, cons3_two]; ring

theorem matL14Minus_mul_generic (s y u t : F) :
    matL14Minus s y * matL14Generic u t = matL14Minus (s * t) (y * u) := by
  apply mat3_eq_of_entries <;> rw [mat3_mul_apply] <;>
    simp only [matL14Minus, matL14Generic, cons3_zero, cons3_one, cons3_two] <;> ring

theorem matL14Generic_mul_minus_one (s y : F) :
    matL14Generic s y * matL14Minus 1 1 = matL14Minus s y := by
  apply mat3_eq_of_entries <;> rw [mat3_mul_apply] <;>
    simp only [matL14Generic, matL14Minus, cons3_zero, cons3_one, cons3_two] <;> ring

theorem matL14Minus_one_mul_minus_one :
    matL14Minus (1 : F) 1 * matL14Minus 1 1 = 1 := by
  apply mat3_eq_of_entries <;> rw [mat3_mul_apply] <;>
    simp only [Matrix.one_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
      matL14Minus, cons3_zero, cons3_one, cons3_two] <;> ring

theorem matL14Minus_one_conj_generic (u t : F) :
    matL14Minus (1 : F) 1 * matL14Generic u t * matL14Minus 1 1 = matL14Generic t u := by
  apply mat3_eq_of_entries <;>
    rw [mat3_mul_apply, mat3_mul_apply, mat3_mul_apply, mat3_mul_apply] <;>
    simp only [matL14Minus, matL14Generic, cons3_zero, cons3_one, cons3_two] <;> ring

/-- Exact matrix characterization of `Ξ(Aut(L₁₄(-1)))` in characteristic `≠ 2`
(`thm:L14`, equations `(eq:AutL14generic)` and `(eq:AutL14minus)`). -/
theorem xi_L14_minus_mem_iff (hchar : (2 : F) ≠ 0) (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L14 F (-1)) (L14 F (-1)),
      (Leibniz3.xi (cL14 (-1 : F)) (hjacL14 (-1)) f : Matrix.GeneralLinearGroup (Fin 3) F).val =
        M) ↔
      (∃ u t : F, u ≠ 0 ∧ t ≠ 0 ∧ M = matL14Generic u t) ∨
        (∃ s y : F, s ≠ 0 ∧ y ≠ 0 ∧ M = matL14Minus s y) := by
  have hρ0 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hρ1 : (-1 : F) ≠ 1 := fun h ↦ hchar (by linear_combination -h)
  rw [Leibniz3.xi_mem_iff]
  refine ⟨fun ⟨hdet, hlie⟩ ↦ (xi_L14_equations hρ0 hρ1 hdet hlie).imp_right
      fun ⟨_, _, s, y, hs, hy, hM⟩ ↦ ⟨s, y, hs, hy, hM⟩, ?_⟩
  rintro (⟨u, t, hu, ht, rfl⟩ | ⟨s, y, hs, hy, rfl⟩)
  · refine ⟨by simp [hu, ht], lie_of_leftCenter_cols (cL14_left_zero (-1)) rfl rfl fun j m ↦ ?_⟩
    fin_cases j <;> fin_cases m <;> simp [Fin.sum_univ_three, cL14_eval, matL14Generic]
  · refine ⟨by simp [hs, hy], lie_of_leftCenter_cols (cL14_left_zero (-1)) rfl rfl fun j m ↦ ?_⟩
    fin_cases j <;> fin_cases m <;> simp [Fin.sum_univ_three, cL14_eval, matL14Minus]

variable (F) in
/-- Action of `ℤˣ` on `Fˣ × Fˣ` where `-1` interchanges the two multiplicative factors. -/
def swapUnitsAct : ℤˣ →* MulAut (Fˣ × Fˣ) where
  toFun ε :=
    if ε = 1 then 1
    else
      { toFun := Prod.swap, invFun := Prod.swap
        left_inv := Prod.swap_swap, right_inv := Prod.swap_swap, map_mul' := fun _ _ ↦ rfl }
  map_one' := by simp
  map_mul' ε₁ ε₂ := by
    rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> ext ⟨u, t⟩ <;> simp

/-- Semidirect product decomposition `(Fˣ × Fˣ) ⋊ ℤˣ ≃* Aut(L₁₄(-1))` in characteristic `≠ 2`,
where the nontrivial element of `ℤˣ` interchanges the two `Fˣ` factors (`thm:L14`). -/
noncomputable def autL14MinusMulEquiv (hchar : (2 : F) ≠ 0) :
    ((Fˣ × Fˣ) ⋊[swapUnitsAct F] ℤˣ) ≃* LeibnizEquiv F (L14 F (-1)) (L14 F (-1)) := by
  let N : Subgroup (LeibnizEquiv F (L14 F (-1)) (L14 F (-1))) :=
    { carrier := {f | ∃ u t : F, u ≠ 0 ∧ t ≠ 0 ∧
        (Leibniz3.xi (cL14 (-1 : F)) (hjacL14 (-1)) f).val = matL14Generic u t}
      one_mem' := ⟨1, 1, one_ne_zero, one_ne_zero, by
        rw [map_one, Units.val_one]; apply mat3_eq_of_entries <;> simp [matL14Generic, cons3_two]⟩
      mul_mem' := fun {f g} ⟨u₁, t₁, hu₁, ht₁, hf⟩ ⟨u₂, t₂, hu₂, ht₂, hg⟩ ↦
        ⟨u₁ * u₂, t₁ * t₂, mul_ne_zero hu₁ hu₂, mul_ne_zero ht₁ ht₂, by
          rw [map_mul, Units.val_mul, hf, hg, matL14Generic_mul]⟩
      inv_mem' := fun {f} ⟨u, t, hu, ht, hf⟩ ↦
        ⟨u⁻¹, t⁻¹, inv_ne_zero hu, inv_ne_zero ht, xi_inv_eq_of_mul_eq_one f hf (by
          rw [matL14Generic_mul]; apply mat3_eq_of_entries <;>
            simp [matL14Generic, cons3_two, mul_inv_cancel₀ hu, mul_inv_cancel₀ ht])⟩ }
  have hexτ : ∃ f : LeibnizEquiv F (L14 F (-1)) (L14 F (-1)),
      (Leibniz3.xi (cL14 (-1 : F)) (hjacL14 (-1)) f).val = matL14Minus 1 1 :=
    (xi_L14_minus_mem_iff hchar (matL14Minus 1 1)).mpr
      (Or.inr ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩)
  let τ := hexτ.choose
  have hτ : (Leibniz3.xi (cL14 (-1 : F)) (hjacL14 (-1)) τ).val = matL14Minus 1 1 := hexτ.choose_spec
  have hτ_sq : τ * τ = 1 := by
    apply Leibniz3.xi_injective (cL14 (-1 : F)) (hjacL14 (-1)); apply Units.ext
    rw [map_mul, Units.val_mul, hτ, matL14Minus_one_mul_minus_one, map_one, Units.val_one]
  let eN : (Fˣ × Fˣ) ≃* N :=
    mulEquivSubgroupOfXi (hjacL14 (-1)) N diagUnitsHomGL diagUnitsHomGL_injective
      (fun f ↦ ⟨fun ⟨u, t, hu, ht, hf⟩ ↦ ⟨(Units.mk0 u hu, Units.mk0 t ht), hf.symm⟩,
        fun ⟨⟨u, t⟩, hp⟩ ↦ ⟨(u : F), (t : F), u.ne_zero, t.ne_zero, hp.symm⟩⟩)
      (fun ⟨u, t⟩ ↦ (xi_L14_minus_mem_iff hchar (matL14Generic u t)).mpr
        (Or.inl ⟨u, t, u.ne_zero, t.ne_zero, rfl⟩))
  refine semidirectOrderTwoMulEquiv eN τ hτ_sq ?_ ?_ (swapUnitsAct F) ?_
  · rintro ⟨u, t, _, _, hfN⟩; rw [hfN] at hτ
    have h00 := congr_fun (congr_fun hτ 0) 0
    simp only [matL14Generic, matL14Minus, cons3_zero] at h00
    exact hchar (by linear_combination h00)
  · intro f
    rcases (xi_L14_minus_mem_iff hchar
        (Leibniz3.xi (cL14 (-1 : F)) (hjacL14 (-1)) f).val).mp ⟨f, rfl⟩ with
      ⟨u, t, hu, ht, hf⟩ | ⟨s, y, hs, hy, hf⟩
    · exact ⟨f, ⟨u, t, hu, ht, hf⟩, Or.inl (mul_one f)⟩
    · obtain ⟨n, hn⟩ := (xi_L14_minus_mem_iff hchar (matL14Generic s y)).mpr
        (Or.inl ⟨s, y, hs, hy, rfl⟩)
      refine ⟨n, ⟨s, y, hs, hy, hn⟩, Or.inr ?_⟩
      apply Leibniz3.xi_injective (cL14 (-1 : F)) (hjacL14 (-1)); apply Units.ext
      rw [map_mul, Units.val_mul, hn, hτ, hf, matL14Generic_mul_minus_one]
  · rintro ⟨u, t⟩
    apply Leibniz3.xi_injective (cL14 (-1 : F)) (hjacL14 (-1)); apply Units.ext
    have heN : ∀ p : Fˣ × Fˣ, (Leibniz3.xi (cL14 (-1 : F)) (hjacL14 (-1)) (eN p : _)).val =
        matL14Generic (p.1 : F) (p.2 : F) := fun p ↦
      ((xi_L14_minus_mem_iff hchar (matL14Generic p.1 p.2)).mpr
        (Or.inl ⟨p.1, p.2, p.1.ne_zero, p.2.ne_zero, rfl⟩)).choose_spec
    rw [heN, map_mul, map_mul, Units.val_mul, Units.val_mul, inv_eq_of_mul_eq_one_left hτ_sq,
      hτ, heN, matL14Minus_one_conj_generic]
    simp [swapUnitsAct]

/-! ### Automorphism group of `L₁₅` (`tab:summary`) -/

/-- Automorphism matrix `![![1, 0, 0], ![a - 1, a, 0], ![b - a + 1, b, a]]` of `L₁₅`
(`tab:summary`). -/
def matL15 (a b : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![1, 0, 0], ![a - 1, a, 0], ![b - a + 1, b, a]]

/-- Determinant of `matL15 a b` is `a ^ 2`. -/
@[simp] theorem det_matL15 (a b : F) : (matL15 a b).det = a ^ 2 := by
  rw [Matrix.det_fin_three]; simp only [matL15, cons3_zero, cons3_one, cons3_two]; ring

private theorem matL15_mul (a₁ b₁ a₂ b₂ : F) :
    matL15 a₁ b₁ * matL15 a₂ b₂ = matL15 (a₁ * a₂) (b₁ * a₂ + a₁ * b₂) := by
  apply mat3_eq_of_entries <;> rw [mat3_mul_apply] <;>
    simp only [matL15, cons3_zero, cons3_one, cons3_two] <;> ring

private theorem cL15_eval (i j k : Fin 3) :
    cL15 F i j k = if i.val = 0 ∧ j.val = 0 ∧ k.val = 1 then 1
      else if i.val = 0 ∧ j.val = 1 ∧ k.val = 1 then 1
      else if i.val = 0 ∧ j.val = 1 ∧ k.val = 2 then 1
      else if i.val = 0 ∧ j.val = 2 ∧ k.val = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private theorem cL15_left_zero (i j k : Fin 3) (hi : i ≠ 0) : cL15 F i j k = 0 := by
  simp [cL15_eval, hi]

/-- Exact matrix characterization of `Ξ(Aut(L₁₅))` (`tab:summary`): matrices
`![![1, 0, 0], ![a - 1, a, 0], ![b - a + 1, b, a]]` with `a ≠ 0` and `b : F`. -/
theorem xi_L15_mem_iff (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L15 F) (L15 F),
      (Leibniz3.xi (cL15 F) (hjacL15 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      ∃ a b : F, a ≠ 0 ∧ M = matL15 a b := by
  rw [Leibniz3.xi_mem_iff]
  constructor
  · rintro ⟨hdet, hlie⟩
    obtain ⟨h01, h02⟩ := top_row_zeros_of_leftCenter cL15_left_zero rfl hdet hlie
    have h00_1 := xi_bracket_entry hlie 0 0 1; have h00_2 := xi_bracket_entry hlie 0 0 2
    have h01_2 := xi_bracket_entry hlie 0 1 2
    have h02_1 := xi_bracket_entry hlie 0 2 1; have h02_2 := xi_bracket_entry hlie 0 2 2
    simp only [Fin.sum_univ_three, cL15_eval, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceEqDiff, and_self, and_true, and_false, false_and, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h00_1 h00_2 h01_2 h02_1 h02_2
    simp only [h02, mul_zero, zero_add] at h00_1 h00_2 h01_2 h02_1 h02_2
    have hdet' : M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) ≠ 0 := by
      rw [Matrix.det_fin_three, h01, h02] at hdet; convert hdet using 1; ring
    have h12_eq : M 1 2 = (1 - M 0 0) * M 2 2 := by
      calc M 1 2 = M 2 2 - (M 0 0 * M 1 2 + M 0 0 * M 2 2) + M 0 0 * M 1 2 := by
            rw [h02_2, h02_1]; ring
        _ = (1 - M 0 0) * M 2 2 := by ring
    have h22_ne : M 2 2 ≠ 0 := by
      intro h22
      have h12 : M 1 2 = 0 := by rw [h12_eq, h22, mul_zero]
      exact hdet' (by simp [h12, h22])
    have h00_sq : (M 0 0 - 1) ^ 2 * M 2 2 = 0 := by
      have hsub2 : (M 0 0 - 1) * M 2 2 = -M 1 2 := by rw [h12_eq]; ring
      calc (M 0 0 - 1) ^ 2 * M 2 2 = (M 0 0 - 1) * ((M 0 0 - 1) * M 2 2) := by ring
        _ = -(M 0 0 * M 1 2 - M 1 2) := by rw [hsub2]; ring
        _ = 0 := by rw [h02_1, sub_self, neg_zero]
    have h00_sq0 : (M 0 0 - 1) * (M 0 0 - 1) = 0 := by
      simpa [sq] using (mul_eq_zero.mp h00_sq).resolve_right h22_ne
    have h00 : M 0 0 = 1 := sub_eq_zero.mp (Or.elim (mul_eq_zero.mp h00_sq0) id id)
    have h12 : M 1 2 = 0 := by rw [h12_eq, h00, sub_self, zero_mul]
    rw [h00] at h00_1 h00_2 h01_2
    have h11 : M 1 1 = 1 + M 1 0 := by linear_combination -h00_1
    have h10 : M 1 0 = M 1 1 - 1 := by linear_combination -h11
    have h21 : M 2 1 = M 1 0 + M 2 0 := by linear_combination -h00_2
    have h20 : M 2 0 = M 2 1 - M 1 1 + 1 := by linear_combination -h21 - h10
    have h22 : M 2 2 = M 1 1 := by linear_combination -h01_2
    refine ⟨M 1 1, M 2 1, h22 ▸ h22_ne, ?_⟩
    apply mat3_eq_of_entries <;>
      simp only [matL15, cons3_zero, cons3_one, cons3_two, h00, h01, h02, h10, h12, h20, h22]
  · rintro ⟨a, b, ha, rfl⟩
    refine ⟨by simp [ha], lie_of_leftCenter_cols cL15_left_zero rfl rfl fun j m ↦ ?_⟩
    fin_cases j <;> fin_cases m <;> simp [Fin.sum_univ_three, cL15_eval, matL15, add_comm]

/-- Direct product isomorphism `Multiplicative F × Fˣ ≃* Aut(L₁₅)` (`tab:summary`). -/
noncomputable def autL15MulEquiv :
    (Multiplicative F × Fˣ) ≃* LeibnizEquiv F (L15 F) (L15 F) := by
  let φ : (Multiplicative F × Fˣ) →* Matrix.GeneralLinearGroup (Fin 3) F :=
    { toFun := fun p ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero
        (matL15 (p.2 : F) ((p.2 : F) * Multiplicative.toAdd p.1))
        (by rw [det_matL15]; exact pow_ne_zero 2 p.2.ne_zero)
      map_one' := Units.ext (by
        change matL15 ((1 : Fˣ) : F)
          (((1 : Fˣ) : F) * Multiplicative.toAdd (1 : Multiplicative F)) = 1
        apply mat3_eq_of_entries <;> simp [matL15, cons3_two])
      map_mul' := fun p q ↦ Units.ext (by
        change matL15 ((p.2 * q.2 : Fˣ) : F)
            (((p.2 * q.2 : Fˣ) : F) * Multiplicative.toAdd (p.1 * q.1)) =
          matL15 (p.2 : F) ((p.2 : F) * Multiplicative.toAdd p.1) *
            matL15 (q.2 : F) ((q.2 : F) * Multiplicative.toAdd q.1)
        rw [matL15_mul]; congr 1; simp only [Units.val_mul, toAdd_mul]; ring) }
  have hφ_val : ∀ p : Multiplicative F × Fˣ,
      (φ p).val = matL15 (p.2 : F) ((p.2 : F) * Multiplicative.toAdd p.1) := fun _ ↦ rfl
  have hφ : Function.Injective φ := fun p q hpq ↦ by
    have hm : (φ p).val = (φ q).val := congrArg Units.val hpq
    rw [hφ_val, hφ_val] at hm
    have h11 : (p.2 : F) = (q.2 : F) := congr_fun (congr_fun hm 1) 1
    have h21 : (p.2 : F) * Multiplicative.toAdd p.1 =
        (q.2 : F) * Multiplicative.toAdd q.1 := congr_fun (congr_fun hm 2) 1
    have hu : p.2 = q.2 := Units.ext h11
    have hc : Multiplicative.toAdd p.1 = Multiplicative.toAdd q.1 :=
      mul_left_cancel₀ q.2.ne_zero (hu ▸ h21)
    exact Prod.ext (Multiplicative.toAdd.injective hc) hu
  refine mulEquivOfXi (hjacL15 F) φ hφ fun M ↦ ?_
  rw [xi_L15_mem_iff]
  exact ⟨fun ⟨a, b, ha, h⟩ ↦ ⟨(Multiplicative.ofAdd (a⁻¹ * b), Units.mk0 a ha), by
      rw [hφ_val, h]; simp only [Units.val_mk0, toAdd_ofAdd]; congr 1; field_simp⟩,
    fun ⟨⟨c, u⟩, h⟩ ↦ ⟨(u : F), (u : F) * Multiplicative.toAdd c, u.ne_zero,
      h.symm.trans (hφ_val (c, u))⟩⟩

/-! ### Automorphism group of `L₁₆(β, γ)` (`thm:L16`) -/

/-- The quadratic polynomial `X² - γ X - β` defining `L₁₆(β, γ)` (`thm:L16`). -/
@[expose] noncomputable def polyL16 (β γ : F) : Polynomial F :=
  Polynomial.X ^ 2 - Polynomial.C γ * Polynomial.X - Polynomial.C β

private theorem polyL16_natDegree (β γ : F) : (polyL16 β γ).natDegree = 2 := by
  have h : (polyL16 β γ).degree = 2 := by
    have hsub : polyL16 β γ =
        Polynomial.X ^ 2 - (Polynomial.C γ * Polynomial.X + Polynomial.C β) := by
      simp only [polyL16]; ring
    rw [hsub, Polynomial.degree_sub_eq_left_of_degree_lt]
    · simp
    · calc (Polynomial.C γ * Polynomial.X + Polynomial.C β).degree
          ≤ max (Polynomial.C γ * Polynomial.X).degree (Polynomial.C β).degree :=
            Polynomial.degree_add_le _ _
        _ ≤ max ((0 : WithBot ℕ) + 1) 0 := max_le_max
              (le_trans (Polynomial.degree_mul_le _ _)
                (add_le_add Polynomial.degree_C_le (by simp)))
              Polynomial.degree_C_le
        _ < (Polynomial.X ^ 2 : Polynomial F).degree := by simp
  exact Polynomial.natDegree_eq_of_degree_eq_some h

/-- Irreducibility of `X² - γ X - β` implies `β ≠ 0` (`thm:L16`). -/
theorem beta_ne_zero_of_irreducible {β γ : F} (hirr : Irreducible (polyL16 β γ)) : β ≠ 0 := by
  intro hβ
  have hfac : polyL16 β γ = Polynomial.X * (Polynomial.X - Polynomial.C γ) := by
    simp only [polyL16, hβ, map_zero, sub_zero]; ring
  rw [hfac] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hX | hXg
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hX; simp at hdeg
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hXg
    rw [Polynomial.natDegree_X_sub_C] at hdeg; omega

private theorem quadratic_norm_ne_zero {β γ : F} (hirr : Irreducible (polyL16 β γ))
    {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 + γ * a * b - β * b ^ 2 ≠ 0 := by
  by_cases hb : b = 0
  · subst hb; simpa using pow_ne_zero 2 (hab.resolve_right (not_not.mpr rfl))
  · intro hnorm
    have hroot : Polynomial.IsRoot (polyL16 β γ) (-a / b) := by
      rw [Polynomial.IsRoot, polyL16]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C]
      have hdiv : (-a / b) ^ 2 - γ * (-a / b) - β =
          (a ^ 2 + γ * a * b - β * b ^ 2) / b ^ 2 := by field_simp; ring
      rw [hdiv, hnorm, zero_div]
    rcases (hirr.dvd_iff).mp (Polynomial.dvd_iff_isRoot.mpr hroot) with hunit | ⟨u, hu⟩
    · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
      rw [Polynomial.natDegree_X_sub_C] at hdeg; omega
    · have hdeg := congrArg Polynomial.natDegree hu
      rw [Polynomial.natDegree_mul hirr.ne_zero u.ne_zero, polyL16_natDegree,
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, Polynomial.natDegree_X_sub_C] at hdeg
      omega

/-- Primary automorphism matrix of `L₁₆(β, γ)` (`thm:L16`, equation `(eq:AutL16plus)`). -/
def matL16Plus (β γ a b : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![1, 0, 0], ![b - γ * (a - 1) / β, a, β * b], ![(a - 1) / β, b, a + γ * b]]

/-- Determinant of `matL16Plus β γ a b` is `a² + γ a b - β b²`. -/
@[simp] theorem det_matL16Plus (β γ a b : F) :
    (matL16Plus β γ a b).det = a ^ 2 + γ * a * b - β * b ^ 2 := by
  rw [Matrix.det_fin_three]; simp only [matL16Plus, cons3_zero, cons3_one, cons3_two]; ring

private theorem matL16Plus_mul {β : F} (hβ : β ≠ 0) (γ a₁ b₁ a₂ b₂ : F) :
    matL16Plus β γ a₁ b₁ * matL16Plus β γ a₂ b₂ =
      matL16Plus β γ (a₁ * a₂ + β * b₁ * b₂) (a₁ * b₂ + b₁ * a₂ + γ * b₁ * b₂) := by
  apply mat3_eq_of_entries <;> rw [mat3_mul_apply] <;>
    simp only [matL16Plus, cons3_zero, cons3_one, cons3_two] <;> field_simp <;> ring

private theorem matL16Plus_zero_inv_right {β : F} (hβ : β ≠ 0) {a b : F}
    (hd : a ^ 2 - β * b ^ 2 ≠ 0) :
    matL16Plus β 0 a b *
      matL16Plus β 0 (a / (a ^ 2 - β * b ^ 2)) (-b / (a ^ 2 - β * b ^ 2)) = 1 := by
  rw [matL16Plus_mul hβ]
  apply mat3_eq_of_entries <;>
    simp only [matL16Plus, Matrix.one_apply, cons3_zero, cons3_one, cons3_two,
      ite_true, ite_false, Fin.reduceEq] <;> field_simp [hβ, hd] <;> ring

/-- Exceptional automorphism matrix of `L₁₆(β, 0)` in characteristic `≠ 2`. -/
def matL16Minus (β a b : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![-1, 0, 0], ![-b, a, -β * b], ![(1 - a) / β, b, -a]]

/-- Determinant of `matL16Minus β a b` is `a² - β b²`. -/
@[simp] theorem det_matL16Minus (β a b : F) : (matL16Minus β a b).det = a ^ 2 - β * b ^ 2 := by
  rw [Matrix.det_fin_three]; simp only [matL16Minus, cons3_zero, cons3_one, cons3_two]; ring

private theorem cL16_eval (β γ : F) (i j k : Fin 3) :
    cL16 β γ i j k = if i.val = 0 ∧ j.val = 0 ∧ k.val = 1 then 1
      else if i.val = 0 ∧ j.val = 1 ∧ k.val = 2 then 1
      else if i.val = 0 ∧ j.val = 2 ∧ k.val = 1 then β
      else if i.val = 0 ∧ j.val = 2 ∧ k.val = 2 then γ else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private theorem cL16_left_zero (β γ : F) (i j k : Fin 3) (hi : i ≠ 0) : cL16 β γ i j k = 0 := by
  simp [cL16_eval, hi]

private theorem xi_L16_equations {β γ : F} (hirr : Irreducible (polyL16 β γ))
    {M : Matrix (Fin 3) (Fin 3) F} (hdet : M.det ≠ 0)
    (hlie : ∀ i j : Fin 3,
      ⁅(⟨M.col i⟩ : Leibniz3 F (cL16 β γ)), (⟨M.col j⟩ : Leibniz3 F (cL16 β γ))⁆ =
        Leibniz3.mk (Matrix.mulVec M (fun k ↦ cL16 β γ i j k))) :
    (∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ M = matL16Plus β γ a b) ∨
      ((2 : F) ≠ 0 ∧ γ = 0 ∧ ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ M = matL16Minus β a b) := by
  have hβ : β ≠ 0 := beta_ne_zero_of_irreducible hirr
  obtain ⟨h01, h02⟩ := top_row_zeros_of_leftCenter (cL16_left_zero β γ) rfl hdet hlie
  have h00_1 := xi_bracket_entry hlie 0 0 1; have h00_2 := xi_bracket_entry hlie 0 0 2
  have h01_1 := xi_bracket_entry hlie 0 1 1; have h01_2 := xi_bracket_entry hlie 0 1 2
  have h02_1 := xi_bracket_entry hlie 0 2 1; have h02_2 := xi_bracket_entry hlie 0 2 2
  simp only [Fin.sum_univ_three, cL16_eval, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.reduceEqDiff, and_self, and_true, and_false, false_and, ↓reduceIte, mul_one, mul_zero,
    add_zero, zero_add] at h00_1 h00_2 h01_1 h01_2 h02_1 h02_2
  simp only [h01, h02, mul_zero, zero_add] at h00_1 h00_2 h01_1 h01_2 h02_1 h02_2
  have hdet' : M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) ≠ 0 := by
    rw [Matrix.det_fin_three, h01, h02] at hdet; convert hdet using 1; ring
  have hsub : M 1 1 * M 2 2 - M 1 2 * M 2 1 ≠ 0 := right_ne_zero_of_mul hdet'
  have eq1a : M 1 1 = M 0 0 ^ 2 + M 0 0 * β * M 2 0 := by linear_combination -h00_1
  have eq1b : M 2 1 = M 0 0 * (M 1 0 + γ * M 2 0) := by linear_combination -h00_2
  have eq2a : M 1 2 = M 0 0 * β * M 2 1 := by linear_combination -h01_1
  have eq2b : M 2 2 = M 0 0 * (M 1 1 + γ * M 2 1) := by linear_combination -h01_2
  have eq3a : β * M 1 1 + γ * M 1 2 = M 0 0 * β * M 2 2 := by linear_combination -h02_1
  have eq3b : β * M 2 1 + γ * M 2 2 = M 0 0 * (M 1 2 + γ * M 2 2) := by linear_combination -h02_2
  have hdet_rel : (-β) * (M 1 1 * M 2 2 - M 1 2 * M 2 1) =
      M 0 0 ^ 2 * (-β) * (M 1 1 * M 2 2 - M 1 2 * M 2 1) := by
    linear_combination (β * M 2 1 + γ * M 2 2) * eq2a + (M 0 0 * β * M 2 1) * eq3b -
      M 2 2 * eq3a - (M 0 0 * β * M 2 2) * eq2b
  have h00_sq : M 0 0 ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination -hdet_rel :
      (M 0 0 ^ 2 - 1) * ((-β) * (M 1 1 * M 2 2 - M 1 2 * M 2 1)) = 0)).resolve_right
    (mul_ne_zero (neg_ne_zero.mpr hβ) hsub))
  have htr_rel : (1 - M 0 0) * γ * (M 1 1 * M 2 2 - M 1 2 * M 2 1) = 0 := by
    linear_combination M 2 2 * eq2a - M 1 2 * eq2b - M 2 1 * eq3a + M 1 1 * eq3b
  have hgamma : (1 - M 0 0) * γ = 0 := (mul_eq_zero.mp htr_rel).resolve_right hsub
  have hab_ne : M 1 1 ≠ 0 ∨ M 2 1 ≠ 0 := by
    by_contra h; push Not at h; exact hsub (by simp [h.1, h.2])
  by_cases h00 : M 0 0 = 1
  · left
    have h12 : M 1 2 = β * M 2 1 := by simpa [h00] using eq2a
    have h22 : M 2 2 = M 1 1 + γ * M 2 1 := by simpa [h00] using eq2b
    have h20 : M 2 0 = (M 1 1 - 1) / β := (eq_div_iff hβ).mpr (by
      have h' : M 1 1 = 1 + β * M 2 0 := by simpa [h00] using eq1a
      linear_combination -h')
    have h10 : M 1 0 = M 2 1 - γ * (M 1 1 - 1) / β := by
      have h : M 1 0 + γ * M 2 0 = M 2 1 := by simpa [h00] using eq1b.symm
      rw [h20] at h; linear_combination h
    refine ⟨M 1 1, M 2 1, hab_ne, ?_⟩
    apply mat3_eq_of_entries <;>
      simp only [matL16Plus, cons3_zero, cons3_one, cons3_two, h00, h01, h02, h10, h12, h20, h22]
  · right
    have hgamma0 : γ = 0 := (mul_eq_zero.mp hgamma).resolve_left (sub_ne_zero.mpr (Ne.symm h00))
    have h00_minus : M 0 0 = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
      (by linear_combination h00_sq : (M 0 0 - 1) * (M 0 0 + 1) = 0)).resolve_left
      (sub_ne_zero.mpr h00))
    have hchar : (2 : F) ≠ 0 := fun h2 ↦ h00 (by linear_combination h00_minus - h2)
    have h12 : M 1 2 = -β * M 2 1 := by simpa [h00_minus] using eq2a
    have h22 : M 2 2 = -M 1 1 := by simpa [h00_minus, hgamma0] using eq2b
    have h20 : M 2 0 = (1 - M 1 1) / β := (eq_div_iff hβ).mpr (by
      have h' : M 1 1 = (-1) ^ 2 + (-1) * β * M 2 0 := by simpa [h00_minus] using eq1a
      linear_combination h')
    have h10 : M 1 0 = -M 2 1 := by
      have h : M 2 1 = -M 1 0 := by simpa [h00_minus, hgamma0] using eq1b
      linear_combination h
    refine ⟨hchar, hgamma0, M 1 1, M 2 1, hab_ne, ?_⟩
    apply mat3_eq_of_entries <;>
      simp only [matL16Minus, cons3_zero, cons3_one, cons3_two, h00_minus, h01, h02, h10, h12,
        h20, h22]

private theorem matL16Plus_preserves_lie {β : F} (hβ : β ≠ 0) (γ a b : F) :
    ∀ i j : Fin 3,
      ⁅(⟨(matL16Plus β γ a b).col i⟩ : Leibniz3 F (cL16 β γ)),
        (⟨(matL16Plus β γ a b).col j⟩ : Leibniz3 F (cL16 β γ))⁆ =
        Leibniz3.mk (Matrix.mulVec (matL16Plus β γ a b) (fun k ↦ cL16 β γ i j k)) := by
  refine lie_of_leftCenter_cols (cL16_left_zero β γ) rfl rfl fun j m ↦ ?_
  fin_cases j <;> fin_cases m <;> simp [Fin.sum_univ_three, cL16_eval, matL16Plus] <;>
    field_simp <;> ring

private theorem matL16Minus_preserves_lie {β : F} (hβ : β ≠ 0) (a b : F) :
    ∀ i j : Fin 3,
      ⁅(⟨(matL16Minus β a b).col i⟩ : Leibniz3 F (cL16 β 0)),
        (⟨(matL16Minus β a b).col j⟩ : Leibniz3 F (cL16 β 0))⁆ =
        Leibniz3.mk (Matrix.mulVec (matL16Minus β a b) (fun k ↦ cL16 β 0 i j k)) := by
  refine lie_of_leftCenter_cols (cL16_left_zero β 0) rfl rfl fun j m ↦ ?_
  fin_cases j <;> fin_cases m <;> simp [Fin.sum_univ_three, cL16_eval, matL16Minus, mul_comm];
    field_simp; ring

/-- Exact matrix characterization of `Ξ(Aut(L₁₆(β, γ)))` when `γ ≠ 0 ∨ char F = 2`
(`thm:L16`, equation `(eq:AutL16plus)`). -/
theorem xi_L16_generic_mem_iff {β γ : F} (hirr : Irreducible (polyL16 β γ))
    (hcase : γ ≠ 0 ∨ (2 : F) = 0) (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L16 F β γ) (L16 F β γ),
      (Leibniz3.xi (cL16 β γ) (hjacL16 β γ) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ M = matL16Plus β γ a b := by
  have hβ : β ≠ 0 := beta_ne_zero_of_irreducible hirr
  rw [Leibniz3.xi_mem_iff]
  refine ⟨fun ⟨hdet, hlie⟩ ↦ (xi_L16_equations hirr hdet hlie).resolve_right
      fun ⟨h2, hgamma, _⟩ ↦ hcase.elim (fun hg ↦ hg hgamma) (fun h2' ↦ h2 h2'), ?_⟩
  rintro ⟨a, b, hab, rfl⟩
  exact ⟨by rw [det_matL16Plus]; exact quadratic_norm_ne_zero hirr hab,
    matL16Plus_preserves_lie hβ γ a b⟩

/-- Linear combination `a + b θ` in `AdjoinRoot (polyL16 β γ)`. -/
noncomputable def adjoinRootL16Mk (β γ a b : F) : AdjoinRoot (polyL16 β γ) :=
  AdjoinRoot.of (polyL16 β γ) a +
    AdjoinRoot.of (polyL16 β γ) b * AdjoinRoot.root (polyL16 β γ)

theorem adjoinRoot_L16_root_sq (β γ : F) :
    (AdjoinRoot.root (polyL16 β γ)) ^ 2 = adjoinRootL16Mk β γ β γ := by
  have hev := AdjoinRoot.eval₂_root (polyL16 β γ)
  conv_lhs at hev => arg 3; unfold polyL16
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C] at hev
  simp only [adjoinRootL16Mk] at hev ⊢
  linear_combination hev

theorem adjoinRootL16_mk_mul (β γ a₁ b₁ a₂ b₂ : F) :
    adjoinRootL16Mk β γ a₁ b₁ * adjoinRootL16Mk β γ a₂ b₂ =
      adjoinRootL16Mk β γ (a₁ * a₂ + β * b₁ * b₂) (a₁ * b₂ + b₁ * a₂ + γ * b₁ * b₂) := by
  have h1 : adjoinRootL16Mk β γ a₁ b₁ * adjoinRootL16Mk β γ a₂ b₂ =
      AdjoinRoot.of (polyL16 β γ) (a₁ * a₂) +
        AdjoinRoot.of (polyL16 β γ) (a₁ * b₂ + b₁ * a₂) * AdjoinRoot.root (polyL16 β γ) +
        AdjoinRoot.of (polyL16 β γ) (b₁ * b₂) * (AdjoinRoot.root (polyL16 β γ)) ^ 2 := by
    simp only [adjoinRootL16Mk, map_add, map_mul]; ring
  rw [h1, adjoinRoot_L16_root_sq]; simp only [adjoinRootL16Mk, map_add, map_mul]; ring

omit [Field F] in
private theorem sum_fin_two_of_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 2)
    (f : Fin n → M) : ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; exact Fin.sum_univ_two f

/-- Constant-term coordinate in `F` of `z : AdjoinRoot (polyL16 β γ)` in the power basis. -/
noncomputable def adjoinRootL16Coord0 {β γ : F} (hirr : Irreducible (polyL16 β γ))
    (z : AdjoinRoot (polyL16 β γ)) : F :=
  (AdjoinRoot.powerBasis hirr.ne_zero).basis.repr z
    ⟨0, by rw [AdjoinRoot.powerBasis_dim, polyL16_natDegree]; omega⟩

/-- Root-coefficient coordinate in `F` of `z : AdjoinRoot (polyL16 β γ)` in the power basis. -/
noncomputable def adjoinRootL16Coord1 {β γ : F} (hirr : Irreducible (polyL16 β γ))
    (z : AdjoinRoot (polyL16 β γ)) : F :=
  (AdjoinRoot.powerBasis hirr.ne_zero).basis.repr z
    ⟨1, by rw [AdjoinRoot.powerBasis_dim, polyL16_natDegree]; omega⟩

theorem adjoinRootL16_eq_coords {β γ : F} (hirr : Irreducible (polyL16 β γ))
    (z : AdjoinRoot (polyL16 β γ)) :
    z = adjoinRootL16Mk β γ (adjoinRootL16Coord0 hirr z) (adjoinRootL16Coord1 hirr z) := by
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, polyL16_natDegree]
  have hsum := pb.basis.sum_repr z
  rw [sum_fin_two_of_eq hdim (fun i ↦ (pb.basis.repr z) i • pb.basis i)] at hsum
  simp only [PowerBasis.basis_eq_pow, pb, AdjoinRoot.powerBasis_gen, pow_zero, pow_one] at hsum
  change z = adjoinRootL16Mk β γ (pb.basis.repr z ⟨0, by omega⟩) (pb.basis.repr z ⟨1, by omega⟩)
  conv_lhs => rw [← hsum]
  simp only [adjoinRootL16Mk, Algebra.smul_def, AdjoinRoot.algebraMap_eq]; ring

theorem adjoinRootL16_coords_mk {β γ : F} (hirr : Irreducible (polyL16 β γ)) (a b : F) :
    adjoinRootL16Coord0 hirr (adjoinRootL16Mk β γ a b) = a ∧
    adjoinRootL16Coord1 hirr (adjoinRootL16Mk β γ a b) = b := by
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hdim : pb.dim = 2 := polyL16_natDegree β γ
  have hrep : adjoinRootL16Mk β γ a b =
      a • pb.basis ⟨0, by omega⟩ + b • pb.basis ⟨1, by omega⟩ := by
    simp [adjoinRootL16Mk, pb, PowerBasis.basis_eq_pow, Algebra.smul_def]
  constructor <;>
    · dsimp only [adjoinRootL16Coord0, adjoinRootL16Coord1]
      rw [hrep, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]; simp

theorem adjoinRootL16_mk_ne_zero {β γ : F} (hirr : Irreducible (polyL16 β γ))
    {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) : adjoinRootL16Mk β γ a b ≠ 0 := by
  intro h0
  obtain ⟨ha, hb⟩ := adjoinRootL16_coords_mk hirr a b
  rw [h0] at ha hb
  simp only [adjoinRootL16Coord0, adjoinRootL16Coord1, map_zero, Finsupp.coe_zero,
    Pi.zero_apply] at ha hb
  rcases hab with ha' | hb'; exacts [ha' ha.symm, hb' hb.symm]

theorem adjoinRootL16_coords_ne_zero {β γ : F} (hirr : Irreducible (polyL16 β γ))
    {z : AdjoinRoot (polyL16 β γ)} (hz : z ≠ 0) :
    adjoinRootL16Coord0 hirr z ≠ 0 ∨ adjoinRootL16Coord1 hirr z ≠ 0 := by
  by_contra h; push Not at h
  apply hz; rw [adjoinRootL16_eq_coords hirr z, h.1, h.2]; simp [adjoinRootL16Mk]

/-- Homomorphism `(AdjoinRoot (polyL16 β γ))ˣ →* GL 3 F` sending `a + b θ` to `matL16Plus`. -/
noncomputable def adjoinRootL16HomGL {β γ : F} (hirr : Irreducible (polyL16 β γ)) :
    (AdjoinRoot (polyL16 β γ))ˣ →* Matrix.GeneralLinearGroup (Fin 3) F := by
  have : Fact (Irreducible (polyL16 β γ)) := ⟨hirr⟩
  exact
    { toFun := fun u ↦
        Matrix.GeneralLinearGroup.mkOfDetNeZero
          (matL16Plus β γ (adjoinRootL16Coord0 hirr u.1) (adjoinRootL16Coord1 hirr u.1))
          (by rw [det_matL16Plus]
              exact quadratic_norm_ne_zero hirr (adjoinRootL16_coords_ne_zero hirr u.ne_zero))
      map_one' := Units.ext (by
        have h1 : (1 : AdjoinRoot (polyL16 β γ)) = adjoinRootL16Mk β γ 1 0 := by
          simp [adjoinRootL16Mk]
        obtain ⟨hc0, hc1⟩ := adjoinRootL16_coords_mk hirr 1 0
        rw [← h1] at hc0 hc1
        change matL16Plus β γ (adjoinRootL16Coord0 hirr 1) (adjoinRootL16Coord1 hirr 1) = 1
        rw [hc0, hc1]; apply mat3_eq_of_entries <;> simp [matL16Plus, cons3_two])
      map_mul' := fun u v ↦ Units.ext (by
        have hβ : β ≠ 0 := beta_ne_zero_of_irreducible hirr
        set a₁ := adjoinRootL16Coord0 hirr u.1; set b₁ := adjoinRootL16Coord1 hirr u.1
        set a₂ := adjoinRootL16Coord0 hirr v.1; set b₂ := adjoinRootL16Coord1 hirr v.1
        have hmul : u.1 * v.1 = adjoinRootL16Mk β γ
            (a₁ * a₂ + β * b₁ * b₂) (a₁ * b₂ + b₁ * a₂ + γ * b₁ * b₂) := by
          conv_lhs => rw [adjoinRootL16_eq_coords hirr u.1, adjoinRootL16_eq_coords hirr v.1]
          exact adjoinRootL16_mk_mul β γ a₁ b₁ a₂ b₂
        obtain ⟨hc0, hc1⟩ := adjoinRootL16_coords_mk hirr
          (a₁ * a₂ + β * b₁ * b₂) (a₁ * b₂ + b₁ * a₂ + γ * b₁ * b₂)
        rw [← hmul] at hc0 hc1
        change matL16Plus β γ (adjoinRootL16Coord0 hirr (u.1 * v.1))
            (adjoinRootL16Coord1 hirr (u.1 * v.1)) =
          matL16Plus β γ a₁ b₁ * matL16Plus β γ a₂ b₂
        rw [hc0, hc1, matL16Plus_mul hβ]) }

theorem adjoinRootL16HomGL_injective {β γ : F} (hirr : Irreducible (polyL16 β γ)) :
    Function.Injective (adjoinRootL16HomGL hirr) := by
  intro u v huv
  have hm : (adjoinRootL16HomGL hirr u).val = (adjoinRootL16HomGL hirr v).val :=
    congrArg Units.val huv
  have ha : adjoinRootL16Coord0 hirr u.1 = adjoinRootL16Coord0 hirr v.1 :=
    congr_fun (congr_fun hm 1) 1
  have hb : adjoinRootL16Coord1 hirr u.1 = adjoinRootL16Coord1 hirr v.1 :=
    congr_fun (congr_fun hm 2) 1
  exact Units.ext (by
    rw [adjoinRootL16_eq_coords hirr u.1, adjoinRootL16_eq_coords hirr v.1, ha, hb])

/-- Group isomorphism `Eˣ ≃* Aut(L₁₆(β, γ))` for `E = AdjoinRoot (X² - γ X - β)` when
`γ ≠ 0 ∨ char F = 2` (`thm:L16`). -/
noncomputable def autL16GenericMulEquiv {β γ : F} (hirr : Irreducible (polyL16 β γ))
    (hcase : γ ≠ 0 ∨ (2 : F) = 0) :
    (AdjoinRoot (polyL16 β γ))ˣ ≃* LeibnizEquiv F (L16 F β γ) (L16 F β γ) := by
  have : Fact (Irreducible (polyL16 β γ)) := ⟨hirr⟩
  refine mulEquivOfXi (hjacL16 β γ) (adjoinRootL16HomGL hirr)
    (adjoinRootL16HomGL_injective hirr) fun M ↦ ?_
  rw [xi_L16_generic_mem_iff hirr hcase]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    let u := Units.mk0 (adjoinRootL16Mk β γ a b) (adjoinRootL16_mk_ne_zero hirr hab)
    obtain ⟨hc0, hc1⟩ := adjoinRootL16_coords_mk hirr a b
    refine ⟨u, ?_⟩
    change matL16Plus β γ (adjoinRootL16Coord0 hirr u.1) (adjoinRootL16Coord1 hirr u.1) = _
    simp only [u, Units.val_mk0, hc0, hc1]
  · rintro ⟨u, rfl⟩
    exact ⟨adjoinRootL16Coord0 hirr u.1, adjoinRootL16Coord1 hirr u.1,
      adjoinRootL16_coords_ne_zero hirr u.ne_zero, rfl⟩

/-- Exact matrix characterization of `Ξ(Aut(L₁₆(β, 0)))` in characteristic `≠ 2`
(`thm:L16`, equations `(eq:AutL16plus)` and `(eq:AutL16minus)`). -/
theorem xi_L16_zero_mem_iff {β : F} (hirr : Irreducible (polyL16 β 0))
    (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L16 F β 0) (L16 F β 0),
      (Leibniz3.xi (cL16 β 0) (hjacL16 β 0) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      (∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ M = matL16Plus β 0 a b) ∨
        (∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ M = matL16Minus β a b) := by
  have hβ : β ≠ 0 := beta_ne_zero_of_irreducible hirr
  rw [Leibniz3.xi_mem_iff]
  refine ⟨fun ⟨hdet, hlie⟩ ↦ (xi_L16_equations hirr hdet hlie).imp_right
      fun ⟨_, _, a, b, hab, hM⟩ ↦ ⟨a, b, hab, hM⟩, ?_⟩
  rintro (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
  · exact ⟨by rw [det_matL16Plus]; exact quadratic_norm_ne_zero hirr hab,
      matL16Plus_preserves_lie hβ 0 a b⟩
  · exact ⟨by rw [det_matL16Minus]; simpa using quadratic_norm_ne_zero hirr hab,
      matL16Minus_preserves_lie hβ a b⟩

theorem polyL16_zero_aeval_neg_root (β : F) :
    Polynomial.aeval (-AdjoinRoot.root (polyL16 β 0)) (polyL16 β 0) = 0 := by
  conv_lhs => arg 2; unfold polyL16
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    AdjoinRoot.algebraMap_eq, map_zero, zero_mul, sub_zero, even_two, Even.neg_pow]
  have hsq := adjoinRoot_L16_root_sq β 0
  simp only [adjoinRootL16Mk, map_zero, zero_mul, add_zero] at hsq; rw [hsq, sub_self]

theorem liftAlgHom_neg_root_involutive (β : F)
    (hroot : Polynomial.aeval (-AdjoinRoot.root (polyL16 β 0)) (polyL16 β 0) = 0)
    (z : AdjoinRoot (polyL16 β 0)) :
    AdjoinRoot.liftAlgHom (polyL16 β 0) (Algebra.ofId F _) (-AdjoinRoot.root (polyL16 β 0)) hroot
      (AdjoinRoot.liftAlgHom (polyL16 β 0) (Algebra.ofId F _)
        (-AdjoinRoot.root (polyL16 β 0)) hroot z) = z := by
  have hσ_root : AdjoinRoot.liftAlgHom (polyL16 β 0) (Algebra.ofId F _)
      (-AdjoinRoot.root (polyL16 β 0)) hroot (AdjoinRoot.root (polyL16 β 0)) =
      -AdjoinRoot.root (polyL16 β 0) :=
    AdjoinRoot.liftAlgHom_root (polyL16 β 0) (Algebra.ofId F _)
      (-AdjoinRoot.root (polyL16 β 0)) hroot
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq]
    induction p using Polynomial.induction_on with
    | C a => simp only [Polynomial.aeval_C, AlgHom.commutes]
    | add p q ihp ihq => simp only [map_add, ihp, ihq]
    | monomial n a _ => simp [← AdjoinRoot.algebraMap_eq, hσ_root]

/-- Field `F`-algebra automorphism of `AdjoinRoot (X² - β)` sending `θ ↦ -θ`. -/
noncomputable def conjRootAlgEquivL16 (β : F) :
    AdjoinRoot (polyL16 β 0) ≃ₐ[F] AdjoinRoot (polyL16 β 0) :=
  let σ := AdjoinRoot.liftAlgHom (polyL16 β 0) (Algebra.ofId F _)
    (-AdjoinRoot.root (polyL16 β 0)) (polyL16_zero_aeval_neg_root β)
  AlgEquiv.ofAlgHom σ σ
    (AlgHom.ext (liftAlgHom_neg_root_involutive β (polyL16_zero_aeval_neg_root β)))
    (AlgHom.ext (liftAlgHom_neg_root_involutive β (polyL16_zero_aeval_neg_root β)))

theorem conjRootAlgEquivL16_involutive (β : F) (z : AdjoinRoot (polyL16 β 0)) :
    conjRootAlgEquivL16 β (conjRootAlgEquivL16 β z) = z :=
  liftAlgHom_neg_root_involutive β (polyL16_zero_aeval_neg_root β) z

/-- Action of `ℤˣ` on `(AdjoinRoot (X² - β))ˣ` where `-1` acts by `a + b θ ↦ a - b θ`. -/
noncomputable def conjRootUnitsActL16 (β : F) : ℤˣ →* MulAut (AdjoinRoot (polyL16 β 0))ˣ where
  toFun ε := if ε = 1 then 1 else Units.mapEquiv (conjRootAlgEquivL16 β).toRingEquiv.toMulEquiv
  map_one' := by simp
  map_mul' ε₁ ε₂ := by
    rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> ext u <;>
      simp [conjRootAlgEquivL16_involutive]

/-- Semidirect product decomposition `Eˣ ⋊ ℤˣ ≃* Aut(L₁₆(β, 0))` in characteristic `≠ 2`, where
the nontrivial element of `ℤˣ` acts on `E = AdjoinRoot (X² - β)` by `a + b θ ↦ a - b θ`. -/
noncomputable def autL16ZeroMulEquiv {β : F} (hirr : Irreducible (polyL16 β 0))
    (hchar : (2 : F) ≠ 0) :
    ((AdjoinRoot (polyL16 β 0))ˣ ⋊[conjRootUnitsActL16 β] ℤˣ) ≃*
      LeibnizEquiv F (L16 F β 0) (L16 F β 0) := by
  have hβ : β ≠ 0 := beta_ne_zero_of_irreducible hirr
  have : Fact (Irreducible (polyL16 β 0)) := ⟨hirr⟩
  let C : Subgroup (LeibnizEquiv F (L16 F β 0) (L16 F β 0)) :=
    { carrier := {f | ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧
        (Leibniz3.xi (cL16 β 0) (hjacL16 β 0) f).val = matL16Plus β 0 a b}
      one_mem' := ⟨1, 0, Or.inl one_ne_zero, by
        rw [map_one, Units.val_one]; apply mat3_eq_of_entries <;> simp [matL16Plus, cons3_two]⟩
      mul_mem' := fun {f g} ⟨a₁, b₁, hab₁, hf⟩ ⟨a₂, b₂, hab₂, hg⟩ ↦ by
        have hdet1 : a₁ ^ 2 + 0 * a₁ * b₁ - β * b₁ ^ 2 ≠ 0 := quadratic_norm_ne_zero hirr hab₁
        have hdet2 : a₂ ^ 2 + 0 * a₂ * b₂ - β * b₂ ^ 2 ≠ 0 := quadratic_norm_ne_zero hirr hab₂
        have hprod_ne : a₁ * a₂ + β * b₁ * b₂ ≠ 0 ∨ a₁ * b₂ + b₁ * a₂ + 0 * b₁ * b₂ ≠ 0 := by
          by_contra h; push Not at h; simp only [zero_mul, add_zero] at h
          have hfac : (a₁ ^ 2 - β * b₁ ^ 2) * (a₂ ^ 2 - β * b₂ ^ 2) = 0 := by
            linear_combination (a₁ * a₂ + β * b₁ * b₂) * h.1 - β * (a₁ * b₂ + b₁ * a₂) * h.2
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact hdet1 (by linear_combination h1)
          · exact hdet2 (by linear_combination h2)
        exact ⟨_, _, hprod_ne, by rw [map_mul, Units.val_mul, hf, hg, matL16Plus_mul hβ]⟩
      inv_mem' := fun {f} ⟨a, b, hab, hf⟩ ↦ by
        let d := a ^ 2 - β * b ^ 2
        have hd : d ≠ 0 := by simpa [d] using quadratic_norm_ne_zero hirr hab
        exact ⟨a / d, -b / d, hab.imp (fun ha ↦ div_ne_zero ha hd)
          (fun hb ↦ div_ne_zero (neg_ne_zero.mpr hb) hd),
          xi_inv_eq_of_mul_eq_one f hf (matL16Plus_zero_inv_right hβ hd)⟩ }
  have hexτ : ∃ f : LeibnizEquiv F (L16 F β 0) (L16 F β 0),
      (Leibniz3.xi (cL16 β 0) (hjacL16 β 0) f).val = matL16Minus β 1 0 :=
    (xi_L16_zero_mem_iff hirr (matL16Minus β 1 0)).mpr (Or.inr ⟨1, 0, Or.inl one_ne_zero, rfl⟩)
  let τ := hexτ.choose
  have hτ : (Leibniz3.xi (cL16 β 0) (hjacL16 β 0) τ).val = matL16Minus β 1 0 := hexτ.choose_spec
  have hτ_sq : τ * τ = 1 := by
    apply Leibniz3.xi_injective (cL16 β 0) (hjacL16 β 0); apply Units.ext
    rw [map_mul, Units.val_mul, hτ, map_one, Units.val_one]
    apply mat3_eq_of_entries <;> rw [mat3_mul_apply] <;>
      simp only [Matrix.one_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
        matL16Minus, cons3_zero, cons3_one, cons3_two] <;> ring
  have hτ_conj_plus : ∀ a b : F,
      matL16Minus β 1 0 * matL16Plus β 0 a b * matL16Minus β 1 0 = matL16Plus β 0 a (-b) :=
    fun a b ↦ by
      apply mat3_eq_of_entries <;>
        rw [mat3_mul_apply, mat3_mul_apply, mat3_mul_apply, mat3_mul_apply] <;>
        simp only [matL16Minus, matL16Plus, cons3_zero, cons3_one, cons3_two] <;>
        field_simp <;> ring
  have hplus_mul_τ : ∀ a b : F, matL16Plus β 0 a b * matL16Minus β 1 0 = matL16Minus β a b :=
    fun a b ↦ by
      apply mat3_eq_of_entries <;> rw [mat3_mul_apply] <;>
        simp only [matL16Minus, matL16Plus, cons3_zero, cons3_one, cons3_two] <;>
        field_simp <;> ring
  let eC : (AdjoinRoot (polyL16 β 0))ˣ ≃* C :=
    mulEquivSubgroupOfXi (hjacL16 β 0) C (adjoinRootL16HomGL hirr)
      (adjoinRootL16HomGL_injective hirr)
      (fun f ↦ ⟨fun ⟨a, b, hab, hf⟩ ↦ by
          obtain ⟨hc0, hc1⟩ := adjoinRootL16_coords_mk hirr a b
          refine ⟨Units.mk0 (adjoinRootL16Mk β 0 a b) (adjoinRootL16_mk_ne_zero hirr hab), ?_⟩
          change matL16Plus β 0 (adjoinRootL16Coord0 hirr _) (adjoinRootL16Coord1 hirr _) = _
          simp only [Units.val_mk0, hc0, hc1, hf],
        fun ⟨u, hu⟩ ↦ ⟨_, _, adjoinRootL16_coords_ne_zero hirr u.ne_zero, hu.symm⟩⟩)
      (fun u ↦ (xi_L16_zero_mem_iff hirr (matL16Plus β 0 _ _)).mpr
        (Or.inl ⟨_, _, adjoinRootL16_coords_ne_zero hirr u.ne_zero, rfl⟩))
  refine semidirectOrderTwoMulEquiv eC τ hτ_sq ?_ ?_ (conjRootUnitsActL16 β) ?_
  · rintro ⟨a, b, _, hfC⟩; rw [hfC] at hτ
    have h00 := congr_fun (congr_fun hτ 0) 0
    simp only [matL16Plus, matL16Minus, cons3_zero] at h00
    exact hchar (by linear_combination h00)
  · intro f
    rcases (xi_L16_zero_mem_iff hirr (Leibniz3.xi (cL16 β 0) (hjacL16 β 0) f).val).mp
        ⟨f, rfl⟩ with ⟨a, b, hab, hf⟩ | ⟨a, b, hab, hf⟩
    · exact ⟨f, ⟨a, b, hab, hf⟩, Or.inl (mul_one f)⟩
    · obtain ⟨c, hc⟩ :=
        (xi_L16_zero_mem_iff hirr (matL16Plus β 0 a b)).mpr (Or.inl ⟨a, b, hab, rfl⟩)
      refine ⟨c, ⟨a, b, hab, hc⟩, Or.inr ?_⟩
      apply Leibniz3.xi_injective (cL16 β 0) (hjacL16 β 0); apply Units.ext
      rw [map_mul, Units.val_mul, hc, hτ, hplus_mul_τ, hf]
  · intro u
    apply Leibniz3.xi_injective (cL16 β 0) (hjacL16 β 0); apply Units.ext
    have heC : ∀ v : (AdjoinRoot (polyL16 β 0))ˣ,
        (Leibniz3.xi (cL16 β 0) (hjacL16 β 0) (eC v : _)).val =
          matL16Plus β 0 (adjoinRootL16Coord0 hirr v.1) (adjoinRootL16Coord1 hirr v.1) := fun v ↦
      ((xi_L16_zero_mem_iff hirr (matL16Plus β 0 _ _)).mpr
        (Or.inl ⟨_, _, adjoinRootL16_coords_ne_zero hirr v.ne_zero, rfl⟩)).choose_spec
    rw [heC, map_mul, map_mul, Units.val_mul, Units.val_mul, inv_eq_of_mul_eq_one_left hτ_sq,
      hτ, heC, hτ_conj_plus]
    have hneg1 : (-1 : ℤˣ) ≠ 1 := by decide
    have hσu : (conjRootUnitsActL16 β (-1) u).1 =
        adjoinRootL16Mk β 0 (adjoinRootL16Coord0 hirr u.1) (-adjoinRootL16Coord1 hirr u.1) := by
      simp only [conjRootUnitsActL16, MonoidHom.coe_mk, OneHom.coe_mk, hneg1, ↓reduceIte]
      change conjRootAlgEquivL16 β u.1 = _
      conv_lhs => rw [adjoinRootL16_eq_coords hirr u.1]
      simp only [adjoinRootL16Mk, map_add, map_mul, map_neg, ← AdjoinRoot.algebraMap_eq,
        AlgEquiv.commutes]
      have hroot : conjRootAlgEquivL16 β (AdjoinRoot.root (polyL16 β 0)) =
          -AdjoinRoot.root (polyL16 β 0) :=
        AdjoinRoot.liftAlgHom_root (polyL16 β 0) (Algebra.ofId F _)
          (-AdjoinRoot.root (polyL16 β 0)) (polyL16_zero_aeval_neg_root β)
      rw [hroot]; ring
    obtain ⟨hc0, hc1⟩ := adjoinRootL16_coords_mk hirr
      (adjoinRootL16Coord0 hirr u.1) (-adjoinRootL16Coord1 hirr u.1)
    rw [← hσu] at hc0 hc1; rw [hc0, hc1]

end DimTwo

end Papers.arxiv_2609_24320
