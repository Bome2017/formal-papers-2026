module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah MacAulay, "Group Theory of the
   Kolakoski Sequence", arXiv:2605.14234, https://arxiv.org/abs/2605.14234. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Profinite.InverseLimit
public import PaperLib.GroupTheory.TreeInvariant.Topology
public import Mathlib.NumberTheory.Padics.RingHoms
public import Papers.arxiv_2605_14234.SubgroupAndOrder

/-!
# Limit Group `J_\infty^{p,q}` on the Infinite Binary Tree

This module formalizes Section 3.5 ("Limit Groups", `kolakoski.tex` lines 669–696) of Noah
MacAulay's preprint *"Group Theory of the Kolakoski Sequence"* (`arXiv:2605.14234`):

1. **Dihedral `2`-adic target `DihTwoAdic` and involution `Φ`**:
   - `DihTwoAdic := GeneralizedDihedral (Multiplicative ℤ_[2])` with constructor `mkDihTwoAdic`,
     projections `dihTwoAdicF` and `dihTwoAdicX`, multiplication/inversion laws, involution
     `phiDihTwoAdic` / `phiDihTwoAdicEquiv`, and modular reduction homomorphisms
     `toZModPowDih k : DihTwoAdic →* Dih (2 ^ k)`.
2. **Full binary tree automorphisms `TreeAutOp` and truncations**:
   - `TreeAutOp := (TreeAut (Fin 2))ᵐᵒᵖ` with profinite topology inherited via `MulOpposite`,
     word sections `restrictInf`, root flip `rootFlipInf`, left/right subtrees `leftSubInf`,
     `rightSubInf`, truncation homomorphisms `truncOpHom n : TreeAutOp →* AutOp n`, and
     transition homomorphisms `castOpLE` and `castOpSucc`.
3. **The limit group `J_\infty^{p,q}`**:
   - `IsInJInfty p q g` (`kolakoski.tex` lines 684–693) via `2`-adic functions `ψ` and `Δ` on
     `List (Fin 2)`, together with unit invertibility `isUnit_sum_twoAdic`, equivalence to the
     quotient-by-`(p + q)` recurrence, uniqueness of `(ψ, Δ)` (`psiInfty_deltaInfty_unique`),
     extracted invariants `psiInfty` and `deltaInfty`, the subgroup
     `JInftySubgroup p q ≤ TreeAutOp`, homomorphisms `psiInftyHom` and `deltaInftyHom`, and
     self-similarity (`leftSubInf_mem_JInfty`, `rightSubInf_mem_JInfty`, `restrictInf_mem_JInfty`).

## Main declarations

- `Papers.arxiv_2605_14234.DihTwoAdic`, `Papers.arxiv_2605_14234.mkDihTwoAdic`,
  `Papers.arxiv_2605_14234.dihTwoAdicF`, `Papers.arxiv_2605_14234.dihTwoAdicX`,
  `Papers.arxiv_2605_14234.phiDihTwoAdic`, `Papers.arxiv_2605_14234.phiDihTwoAdicEquiv`,
  `Papers.arxiv_2605_14234.toZModPowDih`
- `Papers.arxiv_2605_14234.TreeAutOp`, `Papers.arxiv_2605_14234.rootFlipInf`,
  `Papers.arxiv_2605_14234.leftSubInf`, `Papers.arxiv_2605_14234.rightSubInf`,
  `Papers.arxiv_2605_14234.restrictInf`, `Papers.arxiv_2605_14234.truncOpHom`,
  `Papers.arxiv_2605_14234.castOpLE`, `Papers.arxiv_2605_14234.castOpSucc`
- `Papers.arxiv_2605_14234.isUnit_sum_twoAdic`, `Papers.arxiv_2605_14234.IsInJInfty`,
  `Papers.arxiv_2605_14234.psiInfty_deltaInfty_unique`,
  `Papers.arxiv_2605_14234.psiInftyAt`, `Papers.arxiv_2605_14234.deltaInftyAt`,
  `Papers.arxiv_2605_14234.psiInfty`, `Papers.arxiv_2605_14234.deltaInfty`,
  `Papers.arxiv_2605_14234.JInftySubgroup`, `Papers.arxiv_2605_14234.psiInftyHom`,
  `Papers.arxiv_2605_14234.deltaInftyHom`, `Papers.arxiv_2605_14234.leftSubInf_mem_JInfty`,
  `Papers.arxiv_2605_14234.rightSubInf_mem_JInfty`,
  `Papers.arxiv_2605_14234.restrictInf_mem_JInfty`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_14234

/-! ### 1. Dihedral `2`-Adic Target `DihTwoAdic` and Involution `Φ` -/

section DihedralTwoAdic

/-- The dihedral `2`-adic group `Dih(ℤ_[2]) := GeneralizedDihedral (Multiplicative ℤ_[2])`
(`kolakoski.tex` line 672), with multiplication `(f₁, x₁)(f₂, x₂) = (f₁ + f₂, x₁ + (-1)^{f₁} x₂)`.
-/
abbrev DihTwoAdic : Type :=
  GeneralizedDihedral (Multiplicative ℤ_[2])

/-- Construct an element `(f, x) : DihTwoAdic` from `f : ZMod 2` and `x : ℤ_[2]`. -/
def mkDihTwoAdic (f : ZMod 2) (x : ℤ_[2]) : DihTwoAdic :=
  ⟨Multiplicative.ofAdd x, Multiplicative.ofAdd f⟩

/-- Reflection-parity coordinate `d_f : ZMod 2` of `d : DihTwoAdic`. -/
def dihTwoAdicF (d : DihTwoAdic) : ZMod 2 :=
  Multiplicative.toAdd d.right

/-- Translation coordinate `d_x : ℤ_[2]` of `d : DihTwoAdic`. -/
def dihTwoAdicX (d : DihTwoAdic) : ℤ_[2] :=
  Multiplicative.toAdd d.left

@[simp, grind =] theorem dihTwoAdicF_mkDihTwoAdic (f : ZMod 2) (x : ℤ_[2]) :
    dihTwoAdicF (mkDihTwoAdic f x) = f := rfl

@[simp, grind =] theorem dihTwoAdicX_mkDihTwoAdic (f : ZMod 2) (x : ℤ_[2]) :
    dihTwoAdicX (mkDihTwoAdic f x) = x := rfl

@[simp, grind =] theorem mkDihTwoAdic_eta (d : DihTwoAdic) :
    mkDihTwoAdic (dihTwoAdicF d) (dihTwoAdicX d) = d :=
  SemidirectProduct.ext rfl rfl

/-- Extensionality for `DihTwoAdic` via `dihTwoAdicF` and `dihTwoAdicX`. -/
@[ext]
theorem ext_dihTwoAdic {d₁ d₂ : DihTwoAdic}
    (hf : dihTwoAdicF d₁ = dihTwoAdicF d₂) (hx : dihTwoAdicX d₁ = dihTwoAdicX d₂) :
    d₁ = d₂ :=
  SemidirectProduct.ext hx hf

@[simp, grind =] theorem mkDihTwoAdic_one : mkDihTwoAdic 0 0 = 1 := rfl
@[simp, grind =] theorem dihTwoAdicF_one : dihTwoAdicF (1 : DihTwoAdic) = 0 := rfl
@[simp, grind =] theorem dihTwoAdicX_one : dihTwoAdicX (1 : DihTwoAdic) = 0 := rfl

private lemma zmod2_cases_lim (f : ZMod 2) : f = 0 ∨ f = 1 := by
  fin_cases f
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exact multiplication rule `(f₁, x₁)(f₂, x₂) = (f₁ + f₂, x₁ + (-1)^{f₁} x₂)` in `DihTwoAdic`.
-/
@[simp, grind =]
theorem mkDihTwoAdic_mul (f₁ f₂ : ZMod 2) (x₁ x₂ : ℤ_[2]) :
    mkDihTwoAdic f₁ x₁ * mkDihTwoAdic f₂ x₂ =
      mkDihTwoAdic (f₁ + f₂) (if f₁ = 0 then x₁ + x₂ else x₁ - x₂) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases_lim f₁ with rfl | rfl
  · refine ext_dihTwoAdic ?_ ?_
    · change Multiplicative.toAdd (1 * Multiplicative.ofAdd f₂) = 0 + f₂
      simp
    · change Multiplicative.toAdd (Multiplicative.ofAdd x₁ *
        GeneralizedDihedral.action (Multiplicative ℤ_[2]) 1 (Multiplicative.ofAdd x₂)) =
        if (0 : ZMod 2) = 0 then x₁ + x₂ else x₁ - x₂
      simp
  · refine ext_dihTwoAdic ?_ ?_
    · change Multiplicative.toAdd (Multiplicative.ofAdd 1 * Multiplicative.ofAdd f₂) = 1 + f₂
      simp
    · change Multiplicative.toAdd (Multiplicative.ofAdd x₁ *
        GeneralizedDihedral.action (Multiplicative ℤ_[2]) (Multiplicative.ofAdd 1)
          (Multiplicative.ofAdd x₂)) =
        if (1 : ZMod 2) = 0 then x₁ + x₂ else x₁ - x₂
      rw [GeneralizedDihedral.action_ofAdd_one, GeneralizedDihedral.invAut_apply,
        toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, ite_eq_right h10, sub_eq_add_neg]

@[simp, grind =]
theorem dihTwoAdicF_mul (d₁ d₂ : DihTwoAdic) :
    dihTwoAdicF (d₁ * d₂) = dihTwoAdicF d₁ + dihTwoAdicF d₂ := by
  conv_lhs => rw [← mkDihTwoAdic_eta d₁, ← mkDihTwoAdic_eta d₂, mkDihTwoAdic_mul,
    dihTwoAdicF_mkDihTwoAdic]

@[simp, grind =]
theorem dihTwoAdicX_mul (d₁ d₂ : DihTwoAdic) :
    dihTwoAdicX (d₁ * d₂) =
      if dihTwoAdicF d₁ = 0 then dihTwoAdicX d₁ + dihTwoAdicX d₂
      else dihTwoAdicX d₁ - dihTwoAdicX d₂ := by
  conv_lhs => rw [← mkDihTwoAdic_eta d₁, ← mkDihTwoAdic_eta d₂, mkDihTwoAdic_mul,
    dihTwoAdicX_mkDihTwoAdic]

@[simp, grind =]
theorem mkDihTwoAdic_inv (f : ZMod 2) (x : ℤ_[2]) :
    (mkDihTwoAdic f x)⁻¹ = mkDihTwoAdic f (if f = 0 then -x else x) := by
  apply inv_eq_of_mul_eq_one_right
  rcases zmod2_cases_lim f with rfl | rfl
  · simp
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [ite_eq_right h10, mkDihTwoAdic_mul, ite_eq_right h10, h11, sub_self, mkDihTwoAdic_one]

@[simp, grind =]
theorem dihTwoAdicF_inv (d : DihTwoAdic) : dihTwoAdicF d⁻¹ = dihTwoAdicF d := by
  conv_lhs => rw [← mkDihTwoAdic_eta d, mkDihTwoAdic_inv, dihTwoAdicF_mkDihTwoAdic]

@[simp, grind =]
theorem dihTwoAdicX_inv (d : DihTwoAdic) :
    dihTwoAdicX d⁻¹ = if dihTwoAdicF d = 0 then -dihTwoAdicX d else dihTwoAdicX d := by
  conv_lhs => rw [← mkDihTwoAdic_eta d, mkDihTwoAdic_inv, dihTwoAdicX_mkDihTwoAdic]

/-- Involution `Φ : Dih(ℤ_[2]) → Dih(ℤ_[2])` (`kolakoski.tex` line 678) defined by
`Φ((f, x)) = (f, δ(f = 1)(p + q)(p - q) - x)`. -/
def phiDihTwoAdic (p q : ℕ) (d : DihTwoAdic) : DihTwoAdic :=
  mkDihTwoAdic (dihTwoAdicF d)
    ((if dihTwoAdicF d = 1 then ((p + q : ℕ) : ℤ_[2]) * ((p : ℤ_[2]) - (q : ℤ_[2])) else 0) -
      dihTwoAdicX d)

/-- Definitional unfolding of `phiDihTwoAdic`. -/
theorem phiDihTwoAdic_def (p q : ℕ) (d : DihTwoAdic) :
    phiDihTwoAdic p q d = mkDihTwoAdic (dihTwoAdicF d)
      ((if dihTwoAdicF d = 1 then ((p + q : ℕ) : ℤ_[2]) * ((p : ℤ_[2]) - (q : ℤ_[2])) else 0) -
        dihTwoAdicX d) := rfl

@[simp, grind =]
theorem dihTwoAdicF_phiDihTwoAdic (p q : ℕ) (d : DihTwoAdic) :
    dihTwoAdicF (phiDihTwoAdic p q d) = dihTwoAdicF d := rfl

@[simp, grind =]
theorem dihTwoAdicX_phiDihTwoAdic (p q : ℕ) (d : DihTwoAdic) :
    dihTwoAdicX (phiDihTwoAdic p q d) =
      (if dihTwoAdicF d = 1 then ((p + q : ℕ) : ℤ_[2]) * ((p : ℤ_[2]) - (q : ℤ_[2])) else 0) -
        dihTwoAdicX d := rfl

@[simp, grind =]
theorem phiDihTwoAdic_involutive (p q : ℕ) : Function.Involutive (phiDihTwoAdic p q) := by
  intro d
  refine ext_dihTwoAdic rfl ?_
  simp

theorem phiDihTwoAdic_phiDihTwoAdic (p q : ℕ) (d : DihTwoAdic) :
    phiDihTwoAdic p q (phiDihTwoAdic p q d) = d :=
  phiDihTwoAdic_involutive p q d

theorem phiDihTwoAdic_mul (p q : ℕ) (d₁ d₂ : DihTwoAdic) :
    phiDihTwoAdic p q (d₁ * d₂) = phiDihTwoAdic p q d₁ * phiDihTwoAdic p q d₂ := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases_lim (dihTwoAdicF d₁) with hf₁ | hf₁ <;>
    rcases zmod2_cases_lim (dihTwoAdicF d₂) with hf₂ | hf₂
  · refine ext_dihTwoAdic (by simp) ?_
    simp [hf₁, hf₂]
    ring
  · refine ext_dihTwoAdic (by simp) ?_
    simp [hf₁, hf₂]
    ring
  · refine ext_dihTwoAdic (by simp) ?_
    simp [hf₁, hf₂, h10]
    ring
  · refine ext_dihTwoAdic (by simp) ?_
    simp [hf₁, hf₂, h10, h11]

/-- `phiDihTwoAdic` bundled as an involutive group automorphism `DihTwoAdic ≃* DihTwoAdic`. -/
def phiDihTwoAdicEquiv (p q : ℕ) : DihTwoAdic ≃* DihTwoAdic where
  toFun := phiDihTwoAdic p q
  invFun := phiDihTwoAdic p q
  left_inv := phiDihTwoAdic_involutive p q
  right_inv := phiDihTwoAdic_involutive p q
  map_mul' := phiDihTwoAdic_mul p q

@[simp, grind =]
theorem phiDihTwoAdicEquiv_apply (p q : ℕ) (d : DihTwoAdic) :
    phiDihTwoAdicEquiv p q d = phiDihTwoAdic p q d := rfl

/-- Reduction homomorphism `DihTwoAdic →* Dih (2 ^ k)` reducing the `ℤ_[2]` coordinate via
`PadicInt.toZModPow k`. -/
def toZModPowDih (k : ℕ) : DihTwoAdic →* Dih (2 ^ k) where
  toFun d := mkDih (dihTwoAdicF d) (PadicInt.toZModPow k (dihTwoAdicX d))
  map_one' := by simp
  map_mul' d₁ d₂ := by
    rcases zmod2_cases_lim (dihTwoAdicF d₁) with hf₁ | hf₁
    · simp [hf₁]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [hf₁, h10]

@[simp, grind =]
theorem dihF_toZModPowDih (k : ℕ) (d : DihTwoAdic) :
    dihF (toZModPowDih k d) = dihTwoAdicF d := rfl

@[simp, grind =]
theorem dihX_toZModPowDih (k : ℕ) (d : DihTwoAdic) :
    dihX (toZModPowDih k d) = PadicInt.toZModPow k (dihTwoAdicX d) := rfl

@[simp, grind =]
theorem toZModPowDih_mkDihTwoAdic (k : ℕ) (f : ZMod 2) (x : ℤ_[2]) :
    toZModPowDih k (mkDihTwoAdic f x) = mkDih f (PadicInt.toZModPow k x) := rfl

/-- `toZModPowDih k` intertwines `phiDihTwoAdic p q` with `phiDih p q (2 ^ k)`. -/
theorem toZModPowDih_phiDihTwoAdic (p q k : ℕ) (d : DihTwoAdic) :
    toZModPowDih k (phiDihTwoAdic p q d) = phiDih p q (2 ^ k) (toZModPowDih k d) := by
  refine ext_dih rfl ?_
  rw [dihX_toZModPowDih, dihTwoAdicX_phiDihTwoAdic, phiDih_def, dihX_mkDih, dihF_toZModPowDih,
    map_sub]
  congr 1
  rcases zmod2_cases_lim (dihTwoAdicF d) with hf | hf
  · simp [hf]
  · simp [hf]

end DihedralTwoAdic

/-! ### 2. Full Tree Automorphisms `TreeAutOp`, Sections, and Truncations -/

section TreeAutOpAPI

/-- Right-acting automorphism group of the infinite binary tree, realized as the multiplicative
opposite `(TreeAut (Fin 2))ᵐᵒᵖ` equipped with the profinite topology. -/
abbrev TreeAutOp : Type :=
  (TreeAut (Fin 2))ᵐᵒᵖ

/-- Root-flip indicator `g_f : ZMod 2` of `g : TreeAutOp`. -/
def rootFlipInf (g : TreeAutOp) : ZMod 2 :=
  if (MulOpposite.unop g).firstLevelPerm 0 = 0 then 0 else 1

/-- Definitional unfolding of `rootFlipInf`. -/
theorem rootFlipInf_def (g : TreeAutOp) :
    rootFlipInf g = if (MulOpposite.unop g).firstLevelPerm 0 = 0 then 0 else 1 := rfl

/-- Vertex section `g|_x : TreeAutOp` of `g : TreeAutOp` at a binary word `x : List (Fin 2)`. -/
def restrictInf (g : TreeAutOp) (x : List (Fin 2)) : TreeAutOp :=
  MulOpposite.op ((MulOpposite.unop g).restrict x)

/-- Definitional unfolding of `restrictInf`. -/
theorem restrictInf_def (g : TreeAutOp) (x : List (Fin 2)) :
    restrictInf g x = MulOpposite.op ((MulOpposite.unop g).restrict x) := rfl

/-- Left subtree section `g_L : TreeAutOp` of `g : TreeAutOp`. -/
def leftSubInf (g : TreeAutOp) : TreeAutOp :=
  MulOpposite.op ((MulOpposite.unop g).restrictLetter 0)

/-- Right subtree section `g_R : TreeAutOp` of `g : TreeAutOp`. -/
def rightSubInf (g : TreeAutOp) : TreeAutOp :=
  MulOpposite.op ((MulOpposite.unop g).restrictLetter 1)

theorem leftSubInf_eq_restrictInf (g : TreeAutOp) : leftSubInf g = restrictInf g [0] := rfl
theorem rightSubInf_eq_restrictInf (g : TreeAutOp) : rightSubInf g = restrictInf g [1] := rfl

@[simp, grind =]
theorem restrictInf_nil (g : TreeAutOp) : restrictInf g [] = g := by
  simp [restrictInf]

@[simp, grind =]
theorem restrictInf_one (x : List (Fin 2)) : restrictInf (1 : TreeAutOp) x = 1 := by
  simp [restrictInf]

@[simp, grind =]
theorem restrictInf_append (g : TreeAutOp) (x y : List (Fin 2)) :
    restrictInf g (x ++ y) = restrictInf (restrictInf g x) y := by
  simp [restrictInf]

@[simp, grind =]
theorem restrictInf_cons_zero (g : TreeAutOp) (x : List (Fin 2)) :
    restrictInf g (0 :: x) = restrictInf (leftSubInf g) x := by
  simp [restrictInf, leftSubInf]

@[simp, grind =]
theorem restrictInf_cons_one (g : TreeAutOp) (x : List (Fin 2)) :
    restrictInf g (1 :: x) = restrictInf (rightSubInf g) x := by
  simp [restrictInf, rightSubInf]

@[simp, grind =]
theorem rootFlipInf_one : rootFlipInf (1 : TreeAutOp) = 0 := by
  simp [rootFlipInf]

@[simp, grind =]
theorem leftSubInf_one : leftSubInf (1 : TreeAutOp) = 1 := by
  simp [leftSubInf]

@[simp, grind =]
theorem rightSubInf_one : rightSubInf (1 : TreeAutOp) = 1 := by
  simp [rightSubInf]

private lemma fin2_cases_lim (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma perm_fin2_firstLevel_spec_inf (σ : Equiv.Perm (Fin 2)) :
    (σ 0 = 0 ∧ σ = 1) ∨ (σ 0 = 1 ∧ σ = Equiv.swap 0 1) := by
  rcases fin2_cases_lim (σ 0) with h0 | h0
  · refine Or.inl ⟨h0, Equiv.ext fun x ↦ ?_⟩
    fin_cases x
    · exact h0
    · rcases fin2_cases_lim (σ 1) with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      · exact h1
  · refine Or.inr ⟨h0, Equiv.ext fun x ↦ ?_⟩
    fin_cases x
    · simpa using h0
    · rcases fin2_cases_lim (σ 1) with h1 | h1
      · exact h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

@[simp, grind =]
theorem rootFlipInf_mul (g h : TreeAutOp) :
    rootFlipInf (g * h) = rootFlipInf g + rootFlipInf h := by
  simp only [rootFlipInf, MulOpposite.unop_mul, TreeAut.firstLevelPerm_mul, Equiv.Perm.mul_apply]
  rcases perm_fin2_firstLevel_spec_inf (MulOpposite.unop g).firstLevelPerm with
      ⟨hg0, hg1⟩ | ⟨hg0, hg1⟩ <;>
    rcases perm_fin2_firstLevel_spec_inf (MulOpposite.unop h).firstLevelPerm with
      ⟨hh0, hh1⟩ | ⟨hh0, hh1⟩
  · simp [hg1, hh1]
  · simp [hg1, hh1]
  · simp [hg1, hh1]
  · simp only [hg1, hh1]; decide

@[simp, grind =]
theorem leftSubInf_mul (g h : TreeAutOp) :
    leftSubInf (g * h) =
      if rootFlipInf g = 0 then leftSubInf g * leftSubInf h else leftSubInf g * rightSubInf h := by
  simp only [leftSubInf, rightSubInf, rootFlipInf, MulOpposite.unop_mul, TreeAut.restrictLetter_mul,
    ← MulOpposite.op_mul]
  rcases perm_fin2_firstLevel_spec_inf (MulOpposite.unop g).firstLevelPerm with
      ⟨hg0, _⟩ | ⟨hg0, _⟩
  · simp [hg0]
  · simp [hg0, show (1 : ZMod 2) ≠ 0 by decide]

@[simp, grind =]
theorem rightSubInf_mul (g h : TreeAutOp) :
    rightSubInf (g * h) =
      if rootFlipInf g = 0 then rightSubInf g * rightSubInf h
      else rightSubInf g * leftSubInf h := by
  simp only [leftSubInf, rightSubInf, rootFlipInf, MulOpposite.unop_mul, TreeAut.restrictLetter_mul,
    ← MulOpposite.op_mul]
  rcases perm_fin2_firstLevel_spec_inf (MulOpposite.unop g).firstLevelPerm with
      ⟨_, hg1⟩ | ⟨_, hg1⟩
  · simp [hg1]
  · simp [hg1, show (1 : ZMod 2) ≠ 0 by decide]

@[simp, grind =]
theorem restrictInf_mul (g h : TreeAutOp) (x : List (Fin 2)) :
    restrictInf (g * h) x = restrictInf g x * restrictInf h ((MulOpposite.unop g) x) := by
  simp only [restrictInf, MulOpposite.unop_mul, TreeAut.restrict_mul, ← MulOpposite.op_mul]

/-- Depth-`n` truncation homomorphism `TreeAutOp →* AutOp n`. -/
def truncOpHom (n : ℕ) : TreeAutOp →* AutOp n where
  toFun g := MulOpposite.op (TreeAut.truncHom n (MulOpposite.unop g))
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem truncOpHom_apply (n : ℕ) (g : TreeAutOp) :
    truncOpHom n g = MulOpposite.op (TreeAut.truncHom n (MulOpposite.unop g)) := rfl

/-- Transition homomorphism `AutOp n →* AutOp m` for `m ≤ n`. -/
def castOpLE {m n : ℕ} (h : m ≤ n) : AutOp n →* AutOp m where
  toFun g := MulOpposite.op (TruncatedTreeAut.castLE h (MulOpposite.unop g))
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem castOpLE_apply {m n : ℕ} (h : m ≤ n) (g : AutOp n) :
    castOpLE h g = MulOpposite.op (TruncatedTreeAut.castLE h (MulOpposite.unop g)) := rfl

/-- Single-step transition homomorphism `AutOp (n + 1) →* AutOp n`. -/
def castOpSucc (n : ℕ) : AutOp (n + 1) →* AutOp n :=
  castOpLE (Nat.le_succ n)

@[simp, grind =]
theorem castOpSucc_apply (n : ℕ) (g : AutOp (n + 1)) :
    castOpSucc n g = castOpLE (Nat.le_succ n) g := rfl

@[simp, grind =]
theorem castOpLE_refl (n : ℕ) (g : AutOp n) : castOpLE (le_refl n) g = g := rfl

@[simp, grind =]
theorem castOpLE_trans {m k n : ℕ} (h₁ : m ≤ k) (h₂ : k ≤ n) (g : AutOp n) :
    castOpLE h₁ (castOpLE h₂ g) = castOpLE (h₁.trans h₂) g := rfl

@[simp, grind =]
theorem castOpLE_truncOpHom {m n : ℕ} (h : m ≤ n) (g : TreeAutOp) :
    castOpLE h (truncOpHom n g) = truncOpHom m g := rfl

@[simp, grind =]
theorem castOpSucc_truncOpHom (n : ℕ) (g : TreeAutOp) :
    castOpSucc n (truncOpHom (n + 1) g) = truncOpHom n g := rfl

@[grind =]
theorem rootFlip_truncOpHom (n : ℕ) (g : TreeAutOp) :
    rootFlip (truncOpHom (n + 1) g) = rootFlipInf g := rfl

@[grind =]
theorem leftSub_truncOpHom (n : ℕ) (g : TreeAutOp) :
    leftSub (truncOpHom (n + 1) g) = truncOpHom n (leftSubInf g) := by
  rw [leftSub_def, truncOpHom_apply, MulOpposite.unop_op,
    TruncatedTreeAut.truncHom_restrictLetter]
  rfl

@[grind =]
theorem rightSub_truncOpHom (n : ℕ) (g : TreeAutOp) :
    rightSub (truncOpHom (n + 1) g) = truncOpHom n (rightSubInf g) := by
  rw [rightSub_def, truncOpHom_apply, MulOpposite.unop_op,
    TruncatedTreeAut.truncHom_restrictLetter]
  rfl

@[grind =]
theorem truncOpHom_restrictInf (n : ℕ) (g : TreeAutOp) (x : List (Fin 2)) :
    truncOpHom n (restrictInf g x) =
      castOpLE (Nat.le_sub_of_add_le (le_refl (n + x.length)))
        (MulOpposite.op ((MulOpposite.unop (truncOpHom (n + x.length) g)).restrict
          ⟨x, rfl⟩)) := by
  apply MulOpposite.unop_injective
  exact (TruncatedTreeAut.castLE_restrict_truncHom (le_refl (n + x.length))
    (MulOpposite.unop g) ⟨x, rfl⟩).symm

@[grind =]
theorem rootFlip_castOpSucc (n : ℕ) (g : AutOp (n + 2)) :
    rootFlip (castOpSucc (n + 1) g) = rootFlip g := by
  obtain ⟨h, hh⟩ := TreeAut.truncHom_surjective (n + 2) (MulOpposite.unop g)
  have hg : g = truncOpHom (n + 2) (MulOpposite.op h) := MulOpposite.unop_injective hh.symm
  rw [hg, castOpSucc_truncOpHom, rootFlip_truncOpHom, rootFlip_truncOpHom]

@[grind =]
theorem leftSub_castOpSucc (n : ℕ) (g : AutOp (n + 2)) :
    leftSub (castOpSucc (n + 1) g) = castOpSucc n (leftSub g) := by
  obtain ⟨h, hh⟩ := TreeAut.truncHom_surjective (n + 2) (MulOpposite.unop g)
  have hg : g = truncOpHom (n + 2) (MulOpposite.op h) := MulOpposite.unop_injective hh.symm
  rw [hg, castOpSucc_truncOpHom, leftSub_truncOpHom, leftSub_truncOpHom, castOpSucc_truncOpHom]

@[grind =]
theorem rightSub_castOpSucc (n : ℕ) (g : AutOp (n + 2)) :
    rightSub (castOpSucc (n + 1) g) = castOpSucc n (rightSub g) := by
  obtain ⟨h, hh⟩ := TreeAut.truncHom_surjective (n + 2) (MulOpposite.unop g)
  have hg : g = truncOpHom (n + 2) (MulOpposite.op h) := MulOpposite.unop_injective hh.symm
  rw [hg, castOpSucc_truncOpHom, rightSub_truncOpHom, rightSub_truncOpHom, castOpSucc_truncOpHom]

theorem truncOpHom_injective {g₁ g₂ : TreeAutOp} (h : ∀ n, truncOpHom n g₁ = truncOpHom n g₂) :
    g₁ = g₂ := by
  apply MulOpposite.unop_injective
  apply TreeAut.truncPiHom_injective
  ext1 n
  exact congrArg MulOpposite.unop (h n)

/-- Continuity of `truncOpHom n : TreeAutOp → AutOp n`. -/
@[continuity, fun_prop]
theorem continuous_truncOpHom (n : ℕ) : Continuous (truncOpHom n) :=
  MulOpposite.continuous_op.comp
    ((TreeAut.continuous_truncHom n).comp MulOpposite.continuous_unop)

/-- Continuity of `restrictInf · x : TreeAutOp → TreeAutOp`. -/
@[continuity, fun_prop]
theorem continuous_restrictInf (x : List (Fin 2)) :
    Continuous (fun g : TreeAutOp ↦ restrictInf g x) :=
  MulOpposite.continuous_op.comp
    ((TreeAut.continuous_restrict x).comp MulOpposite.continuous_unop)

/-- Preimages of singletons under `rootFlipInf : TreeAutOp → ZMod 2` are closed. -/
theorem isClosed_preimage_rootFlipInf (c : ZMod 2) :
    IsClosed (rootFlipInf ⁻¹' {c}) := by
  have h : (rootFlipInf ⁻¹' {c} : Set TreeAutOp) =
      (truncOpHom 1) ⁻¹' {g : AutOp 1 | rootFlip g = c} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, rootFlip_truncOpHom]
  rw [h]
  exact (isClosed_discrete {g : AutOp 1 | rootFlip g = c}).preimage (continuous_truncOpHom 1)

end TreeAutOpAPI

/-! ### 3. The Limit Group `J_\infty^{p,q}`, Uniqueness of `(ψ, Δ)`, and Self-Similarity -/

section JInftyDef

/-- Whenever `p + q` is odd, `((p + q : ℕ) : ℤ_[2])` is a unit in `ℤ_[2]`. -/
theorem isUnit_sum_twoAdic {p q : ℕ} (hpq : Odd (p + q)) : IsUnit ((p + q : ℕ) : ℤ_[2]) := by
  by_contra h
  rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd,
    ← PadicInt.zmodRepr_eq_zero_iff_dvd, PadicInt.zmodRepr_natCast] at h
  obtain ⟨k, hk⟩ := hpq
  omega

/-- Membership predicate for `J_\infty^{p,q} ⊆ TreeAutOp` (`kolakoski.tex` lines 684–693):
there exist functions `ψ : List (Fin 2) → ℤ_[2]` and `Δ : List (Fin 2) → DihTwoAdic` satisfying
`(p + q) ψ(x) = ψ(x ++ [0]) + ψ(x ++ [1])`, `Δ(x) = (g|_x(f), ψ(x ++ [0]) - ψ(x ++ [1]))`, and
`Δ(x ++ [0]) = Φ(Δ(x ++ [1]))` for all `x : List (Fin 2)`. -/
def IsInJInfty (p q : ℕ) (g : TreeAutOp) : Prop :=
  ∃ (ψ : List (Fin 2) → ℤ_[2]) (Δ : List (Fin 2) → DihTwoAdic),
    ∀ x : List (Fin 2),
      ((p + q : ℕ) : ℤ_[2]) * ψ x = ψ (x ++ [0]) + ψ (x ++ [1]) ∧
        Δ x = mkDihTwoAdic (rootFlipInf (restrictInf g x)) (ψ (x ++ [0]) - ψ (x ++ [1])) ∧
        Δ (x ++ [0]) = phiDihTwoAdic p q (Δ (x ++ [1]))

/-- Definitional unfolding of `IsInJInfty`. -/
theorem isInJInfty_def (p q : ℕ) (g : TreeAutOp) :
    IsInJInfty p q g =
      (∃ (ψ : List (Fin 2) → ℤ_[2]) (Δ : List (Fin 2) → DihTwoAdic),
        ∀ x : List (Fin 2),
          ((p + q : ℕ) : ℤ_[2]) * ψ x = ψ (x ++ [0]) + ψ (x ++ [1]) ∧
            Δ x = mkDihTwoAdic (rootFlipInf (restrictInf g x)) (ψ (x ++ [0]) - ψ (x ++ [1])) ∧
            Δ (x ++ [0]) = phiDihTwoAdic p q (Δ (x ++ [1]))) := rfl

/-- Division-by-`(p + q)` form of `IsInJInfty` matching `kolakoski.tex` lines 684–693 directly
when `Odd (p + q)`. -/
theorem isInJInfty_iff_div {p q : ℕ} (hpq : Odd (p + q)) (g : TreeAutOp) :
    IsInJInfty p q g ↔
      ∃ (ψ : List (Fin 2) → ℤ_[2]) (Δ : List (Fin 2) → DihTwoAdic),
        ∀ x : List (Fin 2),
          ψ x = (ψ (x ++ [0]) + ψ (x ++ [1])) *
              Units.val (isUnit_sum_twoAdic hpq).unit⁻¹ ∧
            Δ x = mkDihTwoAdic (rootFlipInf (restrictInf g x)) (ψ (x ++ [0]) - ψ (x ++ [1])) ∧
            Δ (x ++ [0]) = phiDihTwoAdic p q (Δ (x ++ [1])) := by
  let u : ℤ_[2]ˣ := (isUnit_sum_twoAdic hpq).unit
  have hu : Units.val u = ((p + q : ℕ) : ℤ_[2]) := IsUnit.unit_spec _
  have hmul : Units.val u⁻¹ * ((p + q : ℕ) : ℤ_[2]) = 1 := by
    rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hmul' : ((p + q : ℕ) : ℤ_[2]) * Units.val u⁻¹ = 1 := by
    rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have heq : ∀ a b : ℤ_[2], ((p + q : ℕ) : ℤ_[2]) * a = b ↔
      a = b * Units.val u⁻¹ := by
    intro a b
    constructor
    · intro h
      calc a = (Units.val u⁻¹ * ((p + q : ℕ) : ℤ_[2])) * a := by rw [hmul, one_mul]
        _ = b * Units.val u⁻¹ := by rw [mul_assoc, h, mul_comm]
    · intro h
      calc ((p + q : ℕ) : ℤ_[2]) * a
          = (((p + q : ℕ) : ℤ_[2]) * Units.val u⁻¹) * b := by
              rw [h, mul_comm b, ← mul_assoc]
        _ = b := by rw [hmul', one_mul]
  refine ⟨fun ⟨ψ, Δ, h⟩ ↦ ⟨ψ, Δ, fun x ↦ ⟨(heq _ _).mp (h x).1, (h x).2.1, (h x).2.2⟩⟩,
    fun ⟨ψ, Δ, h⟩ ↦ ⟨ψ, Δ, fun x ↦ ⟨(heq _ _).mpr (h x).1, (h x).2.1, (h x).2.2⟩⟩⟩

private lemma two_pow_dvd_of_homog {p q : ℕ} (hpq : Odd (p + q)) (d : List (Fin 2) → ℤ_[2])
    (hd_add : ∀ x, ((p + q : ℕ) : ℤ_[2]) * d x = d (x ++ [0]) + d (x ++ [1]))
    (hd_phi : ∀ x, d (x ++ [0] ++ [0]) - d (x ++ [0] ++ [1]) =
      -(d (x ++ [1] ++ [0]) - d (x ++ [1] ++ [1]))) :
    ∀ k : ℕ, ∀ x : List (Fin 2), (2 : ℤ_[2]) ^ k ∣ d x := by
  have hu2 : IsUnit (((p + q : ℕ) : ℤ_[2]) ^ 2) := (isUnit_sum_twoAdic hpq).pow 2
  intro k
  induction k with
  | zero =>
    intro _
    rw [pow_zero]
    exact one_dvd _
  | succ k ih =>
    intro x
    have hcomb : ((p + q : ℕ) : ℤ_[2]) ^ 2 * d x =
        2 * (d (x ++ [0] ++ [0]) + d (x ++ [1] ++ [0])) := by
      have h0 := hd_add (x ++ [0])
      have h1 := hd_add (x ++ [1])
      have hx := hd_add x
      have hp := hd_phi x
      calc ((p + q : ℕ) : ℤ_[2]) ^ 2 * d x
          = ((p + q : ℕ) : ℤ_[2]) * (((p + q : ℕ) : ℤ_[2]) * d x) := by ring
        _ = ((p + q : ℕ) : ℤ_[2]) * d (x ++ [0]) + ((p + q : ℕ) : ℤ_[2]) * d (x ++ [1]) := by
            rw [hx, mul_add]
        _ = (d (x ++ [0] ++ [0]) + d (x ++ [0] ++ [1])) +
            (d (x ++ [1] ++ [0]) + d (x ++ [1] ++ [1])) := by rw [h0, h1]
        _ = 2 * (d (x ++ [0] ++ [0]) + d (x ++ [1] ++ [0])) -
            ((d (x ++ [0] ++ [0]) - d (x ++ [0] ++ [1])) +
              (d (x ++ [1] ++ [0]) - d (x ++ [1] ++ [1]))) := by ring
        _ = 2 * (d (x ++ [0] ++ [0]) + d (x ++ [1] ++ [0])) := by rw [hp]; ring
    obtain ⟨u, hu⟩ := ih (x ++ [0] ++ [0])
    obtain ⟨v, hv⟩ := ih (x ++ [1] ++ [0])
    have hdvd_prod : (2 : ℤ_[2]) ^ (k + 1) ∣ ((p + q : ℕ) : ℤ_[2]) ^ 2 * d x := by
      rw [hcomb, hu, hv]
      refine ⟨u + v, ?_⟩
      rw [pow_succ']
      ring
    exact hu2.dvd_mul_left.mp hdvd_prod

private lemma eq_zero_of_homog {p q : ℕ} (hpq : Odd (p + q)) (d : List (Fin 2) → ℤ_[2])
    (hd_add : ∀ x, ((p + q : ℕ) : ℤ_[2]) * d x = d (x ++ [0]) + d (x ++ [1]))
    (hd_phi : ∀ x, d (x ++ [0] ++ [0]) - d (x ++ [0] ++ [1]) =
      -(d (x ++ [1] ++ [0]) - d (x ++ [1] ++ [1]))) :
    ∀ x : List (Fin 2), d x = 0 := by
  intro x
  refine PadicInt.ext_of_toZModPow.mp fun k ↦ ?_
  rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact two_pow_dvd_of_homog hpq d hd_add hd_phi k x

private def IsInJInftyWitness (p q : ℕ) (g : TreeAutOp)
    (ψ : List (Fin 2) → ℤ_[2]) (Δ : List (Fin 2) → DihTwoAdic) : Prop :=
  ∀ x : List (Fin 2),
    ((p + q : ℕ) : ℤ_[2]) * ψ x = ψ (x ++ [0]) + ψ (x ++ [1]) ∧
      Δ x = mkDihTwoAdic (rootFlipInf (restrictInf g x)) (ψ (x ++ [0]) - ψ (x ++ [1])) ∧
      Δ (x ++ [0]) = phiDihTwoAdic p q (Δ (x ++ [1]))

/-- Uniqueness of the `2`-adic invariant maps `(ψ, Δ)` witnessing `g ∈ J_\infty^{p,q}` whenever
`Odd (p + q)`. -/
theorem psiInfty_deltaInfty_unique {p q : ℕ} (hpq : Odd (p + q)) {g : TreeAutOp}
    {ψ₁ ψ₂ : List (Fin 2) → ℤ_[2]} {Δ₁ Δ₂ : List (Fin 2) → DihTwoAdic}
    (h₁ : ∀ x, ((p + q : ℕ) : ℤ_[2]) * ψ₁ x = ψ₁ (x ++ [0]) + ψ₁ (x ++ [1]) ∧
      Δ₁ x = mkDihTwoAdic (rootFlipInf (restrictInf g x)) (ψ₁ (x ++ [0]) - ψ₁ (x ++ [1])) ∧
      Δ₁ (x ++ [0]) = phiDihTwoAdic p q (Δ₁ (x ++ [1])))
    (h₂ : ∀ x, ((p + q : ℕ) : ℤ_[2]) * ψ₂ x = ψ₂ (x ++ [0]) + ψ₂ (x ++ [1]) ∧
      Δ₂ x = mkDihTwoAdic (rootFlipInf (restrictInf g x)) (ψ₂ (x ++ [0]) - ψ₂ (x ++ [1])) ∧
      Δ₂ (x ++ [0]) = phiDihTwoAdic p q (Δ₂ (x ++ [1]))) :
    ψ₁ = ψ₂ ∧ Δ₁ = Δ₂ := by
  let d : List (Fin 2) → ℤ_[2] := fun x ↦ ψ₁ x - ψ₂ x
  have hd_add : ∀ x, ((p + q : ℕ) : ℤ_[2]) * d x = d (x ++ [0]) + d (x ++ [1]) := fun x ↦ by
    change ((p + q : ℕ) : ℤ_[2]) * (ψ₁ x - ψ₂ x) =
      (ψ₁ (x ++ [0]) - ψ₂ (x ++ [0])) + (ψ₁ (x ++ [1]) - ψ₂ (x ++ [1]))
    rw [mul_sub, (h₁ x).1, (h₂ x).1]
    ring
  have hd_phi : ∀ x, d (x ++ [0] ++ [0]) - d (x ++ [0] ++ [1]) =
      -(d (x ++ [1] ++ [0]) - d (x ++ [1] ++ [1])) := fun x ↦ by
    have hΔ1 := congrArg dihTwoAdicX (h₁ x).2.2
    have hΔ2 := congrArg dihTwoAdicX (h₂ x).2.2
    rw [(h₁ (x ++ [0])).2.1, (h₁ (x ++ [1])).2.1, dihTwoAdicX_mkDihTwoAdic,
      dihTwoAdicX_phiDihTwoAdic, dihTwoAdicF_mkDihTwoAdic, dihTwoAdicX_mkDihTwoAdic] at hΔ1
    rw [(h₂ (x ++ [0])).2.1, (h₂ (x ++ [1])).2.1, dihTwoAdicX_mkDihTwoAdic,
      dihTwoAdicX_phiDihTwoAdic, dihTwoAdicF_mkDihTwoAdic, dihTwoAdicX_mkDihTwoAdic] at hΔ2
    have hsub := congrArg₂ (· - ·) hΔ1 hΔ2
    change (ψ₁ (x ++ [0] ++ [0]) - ψ₂ (x ++ [0] ++ [0])) -
        (ψ₁ (x ++ [0] ++ [1]) - ψ₂ (x ++ [0] ++ [1])) =
      -((ψ₁ (x ++ [1] ++ [0]) - ψ₂ (x ++ [1] ++ [0])) -
        (ψ₁ (x ++ [1] ++ [1]) - ψ₂ (x ++ [1] ++ [1])))
    have hL : (ψ₁ (x ++ [0] ++ [0]) - ψ₂ (x ++ [0] ++ [0])) -
        (ψ₁ (x ++ [0] ++ [1]) - ψ₂ (x ++ [0] ++ [1])) =
        (ψ₁ (x ++ [0] ++ [0]) - ψ₁ (x ++ [0] ++ [1])) -
          (ψ₂ (x ++ [0] ++ [0]) - ψ₂ (x ++ [0] ++ [1])) := by ring
    rw [hL, hsub]
    ring
  have hd0 := eq_zero_of_homog hpq d hd_add hd_phi
  have hψ : ψ₁ = ψ₂ := funext fun x ↦ sub_eq_zero.mp (hd0 x)
  subst hψ
  refine ⟨rfl, funext fun x ↦ ?_⟩
  rw [(h₁ x).2.1, (h₂ x).2.1]

/-- Canonical `ψ` invariant `J_\infty^{p,q} → ℤ_[2]` at a tree vertex `x` (returning `0` outside
`IsInJInfty`). -/
def psiInftyAt (p q : ℕ) (g : TreeAutOp) (x : List (Fin 2)) : ℤ_[2] := by
  classical
  exact if h : IsInJInfty p q g then h.choose x else 0

/-- Canonical `Δ` invariant `J_\infty^{p,q} → DihTwoAdic` at a tree vertex `x` (returning `1`
outside `IsInJInfty`). -/
def deltaInftyAt (p q : ℕ) (g : TreeAutOp) (x : List (Fin 2)) : DihTwoAdic := by
  classical
  exact if h : IsInJInfty p q g then h.choose_spec.choose x else 1

private lemma psiInftyAt_deltaInftyAt_spec {p q : ℕ} {g : TreeAutOp} (hg : IsInJInfty p q g) :
    IsInJInftyWitness p q g (psiInftyAt p q g) (deltaInftyAt p q g) := by
  classical
  intro x
  have hψ : psiInftyAt p q g = hg.choose :=
    funext fun y ↦ by simp only [psiInftyAt, hg, ↓reduceDIte]
  have hΔ : deltaInftyAt p q g = hg.choose_spec.choose :=
    funext fun y ↦ by simp only [deltaInftyAt, hg, ↓reduceDIte]
  rw [hψ, hΔ]
  exact hg.choose_spec.choose_spec x

theorem psiInftyAt_eq_of_witness {p q : ℕ} (hpq : Odd (p + q)) {g : TreeAutOp}
    {ψ : List (Fin 2) → ℤ_[2]} {Δ : List (Fin 2) → DihTwoAdic}
    (hw : ∀ x, ((p + q : ℕ) : ℤ_[2]) * ψ x = ψ (x ++ [0]) + ψ (x ++ [1]) ∧
      Δ x = mkDihTwoAdic (rootFlipInf (restrictInf g x)) (ψ (x ++ [0]) - ψ (x ++ [1])) ∧
      Δ (x ++ [0]) = phiDihTwoAdic p q (Δ (x ++ [1]))) :
    psiInftyAt p q g = ψ := by
  have hg : IsInJInfty p q g := ⟨ψ, Δ, hw⟩
  exact (psiInfty_deltaInfty_unique hpq (psiInftyAt_deltaInftyAt_spec hg) hw).1

theorem deltaInftyAt_eq_of_witness {p q : ℕ} (hpq : Odd (p + q)) {g : TreeAutOp}
    {ψ : List (Fin 2) → ℤ_[2]} {Δ : List (Fin 2) → DihTwoAdic}
    (hw : ∀ x, ((p + q : ℕ) : ℤ_[2]) * ψ x = ψ (x ++ [0]) + ψ (x ++ [1]) ∧
      Δ x = mkDihTwoAdic (rootFlipInf (restrictInf g x)) (ψ (x ++ [0]) - ψ (x ++ [1])) ∧
      Δ (x ++ [0]) = phiDihTwoAdic p q (Δ (x ++ [1]))) :
    deltaInftyAt p q g = Δ := by
  have hg : IsInJInfty p q g := ⟨ψ, Δ, hw⟩
  exact (psiInfty_deltaInfty_unique hpq (psiInftyAt_deltaInftyAt_spec hg) hw).2

/-- Root-level `2`-adic invariant `ψ_\infty(g) = psiInftyAt p q g []`. -/
def psiInfty (p q : ℕ) (g : TreeAutOp) : ℤ_[2] :=
  psiInftyAt p q g []

/-- Root-level dihedral `2`-adic invariant `Δ_\infty(g) = deltaInftyAt p q g []`. -/
def deltaInfty (p q : ℕ) (g : TreeAutOp) : DihTwoAdic :=
  deltaInftyAt p q g []

@[simp]
theorem psiInftyAt_one (p q : ℕ) (hpq : Odd (p + q)) (x : List (Fin 2)) :
    psiInftyAt p q 1 x = 0 := by
  have hw := psiInftyAt_eq_of_witness hpq (g := (1 : TreeAutOp)) (ψ := fun _ ↦ 0) (Δ := fun _ ↦ 1)
    fun y ↦ by simp [phiDihTwoAdic_def]
  exact congrFun hw x

@[simp]
theorem deltaInftyAt_one (p q : ℕ) (hpq : Odd (p + q)) (x : List (Fin 2)) :
    deltaInftyAt p q 1 x = 1 := by
  have hw := deltaInftyAt_eq_of_witness hpq (g := (1 : TreeAutOp)) (ψ := fun _ ↦ 0)
    (Δ := fun _ ↦ 1) fun y ↦ by simp [phiDihTwoAdic_def]
  exact congrFun hw x

@[simp]
theorem psiInfty_one (p q : ℕ) (hpq : Odd (p + q)) : psiInfty p q 1 = 0 :=
  psiInftyAt_one p q hpq []

@[simp]
theorem deltaInfty_one (p q : ℕ) (hpq : Odd (p + q)) : deltaInfty p q 1 = 1 :=
  deltaInftyAt_one p q hpq []

theorem one_mem_isInJInfty (p q : ℕ) : IsInJInfty p q 1 :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by simp [phiDihTwoAdic_def]⟩

/-- For `g ∈ J_\infty^{p,q}`, both `leftSubInf g` and `rightSubInf g` belong to `J_\infty^{p,q}`.
-/
theorem leftSubInf_mem_isInJInfty {p q : ℕ} (hpq : Odd (p + q)) {g : TreeAutOp}
    (hg : IsInJInfty p q g) :
    IsInJInfty p q (leftSubInf g) ∧
      psiInftyAt p q (leftSubInf g) = (fun x ↦ psiInftyAt p q g (0 :: x)) ∧
      deltaInftyAt p q (leftSubInf g) = (fun x ↦ deltaInftyAt p q g (0 :: x)) := by
  have hw := psiInftyAt_deltaInftyAt_spec hg
  have hwL : IsInJInftyWitness p q (leftSubInf g)
      (fun x ↦ psiInftyAt p q g (0 :: x)) (fun x ↦ deltaInftyAt p q g (0 :: x)) := by
    intro x
    have h0 := hw (0 :: x)
    rw [restrictInf_cons_zero] at h0
    exact h0
  have hL : IsInJInfty p q (leftSubInf g) := ⟨_, _, hwL⟩
  exact ⟨hL, psiInftyAt_eq_of_witness hpq hwL, deltaInftyAt_eq_of_witness hpq hwL⟩

/-- Right subtree self-similarity for `IsInJInfty`. -/
theorem rightSubInf_mem_isInJInfty {p q : ℕ} (hpq : Odd (p + q)) {g : TreeAutOp}
    (hg : IsInJInfty p q g) :
    IsInJInfty p q (rightSubInf g) ∧
      psiInftyAt p q (rightSubInf g) = (fun x ↦ psiInftyAt p q g (1 :: x)) ∧
      deltaInftyAt p q (rightSubInf g) = (fun x ↦ deltaInftyAt p q g (1 :: x)) := by
  have hw := psiInftyAt_deltaInftyAt_spec hg
  have hwR : IsInJInftyWitness p q (rightSubInf g)
      (fun x ↦ psiInftyAt p q g (1 :: x)) (fun x ↦ deltaInftyAt p q g (1 :: x)) := by
    intro x
    have h1 := hw (1 :: x)
    rw [restrictInf_cons_one] at h1
    exact h1
  have hR : IsInJInfty p q (rightSubInf g) := ⟨_, _, hwR⟩
  exact ⟨hR, psiInftyAt_eq_of_witness hpq hwR, deltaInftyAt_eq_of_witness hpq hwR⟩

/-- Vertex-section invariance for `IsInJInfty`: if `g ∈ J_\infty^{p,q}`, then `restrictInf g v`
also belongs to `J_\infty^{p,q}` with shifted invariants `x ↦ ψ(v ++ x)` and `x ↦ Δ(v ++ x)`. -/
theorem restrictInf_mem_isInJInfty {p q : ℕ} (hpq : Odd (p + q)) {g : TreeAutOp}
    (hg : IsInJInfty p q g) (v : List (Fin 2)) :
    IsInJInfty p q (restrictInf g v) ∧
      psiInftyAt p q (restrictInf g v) = (fun x ↦ psiInftyAt p q g (v ++ x)) ∧
      deltaInftyAt p q (restrictInf g v) = (fun x ↦ deltaInftyAt p q g (v ++ x)) := by
  have hw := psiInftyAt_deltaInftyAt_spec hg
  have hwv : IsInJInftyWitness p q (restrictInf g v)
      (fun x ↦ psiInftyAt p q g (v ++ x)) (fun x ↦ deltaInftyAt p q g (v ++ x)) := fun x ↦ by
    simpa only [restrictInf_append, List.append_assoc] using hw (v ++ x)
  exact ⟨⟨_, _, hwv⟩, psiInftyAt_eq_of_witness hpq hwv, deltaInftyAt_eq_of_witness hpq hwv⟩

theorem isInJInfty_mul_iff_witness {p q : ℕ} {g h : TreeAutOp}
    (hg : IsInJInfty p q g) (hh : IsInJInfty p q h) :
    IsInJInfty p q (g * h) ∧
      (Odd (p + q) →
        psiInftyAt p q (g * h) = (fun x ↦ psiInftyAt p q g x +
          psiInftyAt p q h ((MulOpposite.unop g) x)) ∧
        deltaInftyAt p q (g * h) = (fun x ↦ deltaInftyAt p q g x *
          deltaInftyAt p q h ((MulOpposite.unop g) x))) := by
  have hwg := psiInftyAt_deltaInftyAt_spec hg
  have hwh := psiInftyAt_deltaInftyAt_spec hh
  let ψ : List (Fin 2) → ℤ_[2] :=
    fun x ↦ psiInftyAt p q g x + psiInftyAt p q h ((MulOpposite.unop g) x)
  let Δ : List (Fin 2) → DihTwoAdic :=
    fun x ↦ deltaInftyAt p q g x * deltaInftyAt p q h ((MulOpposite.unop g) x)
  have hw : IsInJInftyWitness p q (g * h) ψ Δ := by
    intro x
    set y := (MulOpposite.unop g) x
    have hact0 : (MulOpposite.unop g) (x ++ [0]) =
        if rootFlipInf (restrictInf g x) = 0 then y ++ [0] else y ++ [1] := by
      have hap := (MulOpposite.unop g).apply_append x [0]
      rw [TreeAut.apply_singleton, show (MulOpposite.unop g) x = y from rfl] at hap
      rw [rootFlipInf_def, restrictInf_def, MulOpposite.unop_op]
      rcases perm_fin2_firstLevel_spec_inf ((MulOpposite.unop g).restrict x).firstLevelPerm with
          ⟨h0, _⟩ | ⟨h0, _⟩
      · simp [hap, h0]
      · simp [hap, h0, show (1 : ZMod 2) ≠ 0 by decide]
    have hact1 : (MulOpposite.unop g) (x ++ [1]) =
        if rootFlipInf (restrictInf g x) = 0 then y ++ [1] else y ++ [0] := by
      have hap := (MulOpposite.unop g).apply_append x [1]
      rw [TreeAut.apply_singleton, show (MulOpposite.unop g) x = y from rfl] at hap
      rw [rootFlipInf_def, restrictInf_def, MulOpposite.unop_op]
      rcases perm_fin2_firstLevel_spec_inf ((MulOpposite.unop g).restrict x).firstLevelPerm with
          ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have h11 : ((MulOpposite.unop g).restrict x).firstLevelPerm 1 = 1 := by simp [h1]
        simp [hap, h0, h11]
      · have h10 : ((MulOpposite.unop g).restrict x).firstLevelPerm 1 = 0 := by simp [h1]
        simp [hap, h0, h10, show (1 : ZMod 2) ≠ 0 by decide]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [ψ]
      rw [mul_add, (hwg x).1, (hwh y).1, hact0, hact1]
      rcases zmod2_cases_lim (rootFlipInf (restrictInf g x)) with hgf | hgf
      · rw [hgf, ite_eq_left rfl, ite_eq_left rfl]; ring
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rw [hgf, ite_eq_right h10, ite_eq_right h10]; ring
    · dsimp only [Δ, ψ]
      rw [(hwg x).2.1, (hwh y).2.1, mkDihTwoAdic_mul, restrictInf_mul, rootFlipInf_mul,
        hact0, hact1]
      refine ext_dihTwoAdic rfl ?_
      simp only [dihTwoAdicX_mkDihTwoAdic]
      rcases zmod2_cases_lim (rootFlipInf (restrictInf g x)) with hgf | hgf
      · rw [hgf, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]; ring
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rw [hgf, ite_eq_right h10, ite_eq_right h10, ite_eq_right h10]; ring
    · dsimp only [Δ]
      rw [(hwg x).2.2, phiDihTwoAdic_mul]
      congr 1
      rcases zmod2_cases_lim (rootFlipInf (restrictInf g x)) with hgf | hgf
      · rw [hact0, hact1, hgf, ite_eq_left rfl, ite_eq_left rfl]
        exact (hwh y).2.2
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rw [hact0, hact1, hgf, ite_eq_right h10, ite_eq_right h10, (hwh y).2.2,
          phiDihTwoAdic_phiDihTwoAdic]
  exact ⟨⟨ψ, Δ, hw⟩,
    fun hpq ↦ ⟨psiInftyAt_eq_of_witness hpq hw, deltaInftyAt_eq_of_witness hpq hw⟩⟩

theorem isInJInfty_mul {p q : ℕ} {g h : TreeAutOp}
    (hg : IsInJInfty p q g) (hh : IsInJInfty p q h) : IsInJInfty p q (g * h) :=
  (isInJInfty_mul_iff_witness hg hh).1

theorem isInJInfty_inv {p q : ℕ} {g : TreeAutOp} (hg : IsInJInfty p q g) :
    IsInJInfty p q g⁻¹ := by
  have hwg := psiInftyAt_deltaInftyAt_spec hg
  let ψ : List (Fin 2) → ℤ_[2] := fun x ↦ -psiInftyAt p q g ((MulOpposite.unop g⁻¹) x)
  let Δ : List (Fin 2) → DihTwoAdic := fun x ↦ (deltaInftyAt p q g ((MulOpposite.unop g⁻¹) x))⁻¹
  refine ⟨ψ, Δ, fun x ↦ ?_⟩
  set y := (MulOpposite.unop g⁻¹) x
  have hgy : (MulOpposite.unop g) y = x := by
    change ((MulOpposite.unop g) * (MulOpposite.unop g)⁻¹) x = x
    rw [mul_inv_cancel]
    rfl
  have hinv_cancel : ∀ z : List (Fin 2), (MulOpposite.unop g⁻¹) ((MulOpposite.unop g) z) = z := by
    intro z
    change ((MulOpposite.unop g)⁻¹ * (MulOpposite.unop g)) z = z
    rw [inv_mul_cancel]
    rfl
  have hact0 : (MulOpposite.unop g⁻¹) (x ++ [0]) =
      if rootFlipInf (restrictInf g y) = 0 then y ++ [0] else y ++ [1] := by
    rcases perm_fin2_firstLevel_spec_inf ((MulOpposite.unop g).restrict y).firstLevelPerm with
        ⟨h0, _⟩ | ⟨h0, h1⟩
    · have hap := (MulOpposite.unop g).apply_append y [0]
      rw [TreeAut.apply_singleton, hgy] at hap
      have hf0 : rootFlipInf (restrictInf g y) = 0 := by
        simp [rootFlipInf_def, restrictInf_def, h0]
      have hap0 : (MulOpposite.unop g) (y ++ [0]) = x ++ [0] := by simpa [h0] using hap
      rw [ite_eq_left hf0, ← hap0, hinv_cancel]
    · have hap := (MulOpposite.unop g).apply_append y [1]
      rw [TreeAut.apply_singleton, hgy] at hap
      have hf1 : rootFlipInf (restrictInf g y) ≠ 0 := by
        simp [rootFlipInf_def, restrictInf_def, h0, show (1 : ZMod 2) ≠ 0 by decide]
      have h10 : ((MulOpposite.unop g).restrict y).firstLevelPerm 1 = 0 := by simp [h1]
      have hap0 : (MulOpposite.unop g) (y ++ [1]) = x ++ [0] := by simpa [h10] using hap
      rw [ite_eq_right hf1, ← hap0, hinv_cancel]
  have hact1 : (MulOpposite.unop g⁻¹) (x ++ [1]) =
      if rootFlipInf (restrictInf g y) = 0 then y ++ [1] else y ++ [0] := by
    rcases perm_fin2_firstLevel_spec_inf ((MulOpposite.unop g).restrict y).firstLevelPerm with
        ⟨h0, h1⟩ | ⟨h0, _⟩
    · have hap := (MulOpposite.unop g).apply_append y [1]
      rw [TreeAut.apply_singleton, hgy] at hap
      have hf0 : rootFlipInf (restrictInf g y) = 0 := by
        simp [rootFlipInf_def, restrictInf_def, h0]
      have h11 : ((MulOpposite.unop g).restrict y).firstLevelPerm 1 = 1 := by simp [h1]
      have hap1 : (MulOpposite.unop g) (y ++ [1]) = x ++ [1] := by simpa [h11] using hap
      rw [ite_eq_left hf0, ← hap1, hinv_cancel]
    · have hap := (MulOpposite.unop g).apply_append y [0]
      rw [TreeAut.apply_singleton, hgy] at hap
      have hf1 : rootFlipInf (restrictInf g y) ≠ 0 := by
        simp [rootFlipInf_def, restrictInf_def, h0, show (1 : ZMod 2) ≠ 0 by decide]
      have hap1 : (MulOpposite.unop g) (y ++ [0]) = x ++ [1] := by simpa [h0] using hap
      rw [ite_eq_right hf1, ← hap1, hinv_cancel]
  have hf_eq : rootFlipInf (restrictInf g⁻¹ x) = rootFlipInf (restrictInf g y) := by
    have h1 := congrArg (fun z ↦ rootFlipInf (restrictInf z x)) (inv_mul_cancel g)
    rw [restrictInf_one, rootFlipInf_one, restrictInf_mul, rootFlipInf_mul] at h1
    change rootFlipInf (restrictInf g⁻¹ x) + rootFlipInf (restrictInf g y) = 0 at h1
    rcases zmod2_cases_lim (rootFlipInf (restrictInf g⁻¹ x)) with ha | ha <;>
      rcases zmod2_cases_lim (rootFlipInf (restrictInf g y)) with hb | hb <;>
      rw [ha, hb] at h1 ⊢
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [ψ]
    rw [mul_neg, (hwg y).1, hact0, hact1]
    rcases zmod2_cases_lim (rootFlipInf (restrictInf g y)) with hgf | hgf
    · rw [hgf, ite_eq_left rfl, ite_eq_left rfl]; ring
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [hgf, ite_eq_right h10, ite_eq_right h10]; ring
  · dsimp only [Δ, ψ]
    rw [(hwg y).2.1, mkDihTwoAdic_inv, hf_eq, hact0, hact1]
    refine ext_dihTwoAdic rfl ?_
    simp only [dihTwoAdicX_mkDihTwoAdic]
    rcases zmod2_cases_lim (rootFlipInf (restrictInf g y)) with hgf | hgf
    · rw [hgf, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]; ring
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [hgf, ite_eq_right h10, ite_eq_right h10, ite_eq_right h10]; ring
  · dsimp only [Δ]
    have hphi_inv : ∀ d : DihTwoAdic,
        (phiDihTwoAdic p q d)⁻¹ = phiDihTwoAdic p q d⁻¹ := fun d ↦
      (map_inv (phiDihTwoAdicEquiv p q) d).symm
    rcases zmod2_cases_lim (rootFlipInf (restrictInf g y)) with hgf | hgf
    · rw [hact0, hact1, hgf, ite_eq_left rfl, ite_eq_left rfl, (hwg y).2.2, hphi_inv]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [hact0, hact1, hgf, ite_eq_right h10, ite_eq_right h10, (hwg y).2.2, hphi_inv,
        phiDihTwoAdic_phiDihTwoAdic]

/-- The limit group `J_\infty^{p,q} ≤ TreeAutOp` (`kolakoski.tex` line 671). -/
def JInftySubgroup (p q : ℕ) : Subgroup TreeAutOp where
  carrier := {g | IsInJInfty p q g}
  one_mem' := one_mem_isInJInfty p q
  mul_mem' := isInJInfty_mul
  inv_mem' := isInJInfty_inv

@[simp, grind =]
theorem mem_JInftySubgroup_iff {p q : ℕ} {g : TreeAutOp} :
    g ∈ JInftySubgroup p q ↔ IsInJInfty p q g := Iff.rfl

theorem psiInfty_mul {p q : ℕ} (hpq : Odd (p + q)) {g h : TreeAutOp}
    (hg : g ∈ JInftySubgroup p q) (hh : h ∈ JInftySubgroup p q) :
    psiInfty p q (g * h) = psiInfty p q g + psiInfty p q h := by
  have hψ := congrFun ((isInJInfty_mul_iff_witness hg hh).2 hpq).1 []
  simpa [psiInfty] using hψ

theorem deltaInfty_mul {p q : ℕ} (hpq : Odd (p + q)) {g h : TreeAutOp}
    (hg : g ∈ JInftySubgroup p q) (hh : h ∈ JInftySubgroup p q) :
    deltaInfty p q (g * h) = deltaInfty p q g * deltaInfty p q h := by
  have hΔ := congrFun ((isInJInfty_mul_iff_witness hg hh).2 hpq).2 []
  simpa [deltaInfty] using hΔ

/-- Root-level `2`-adic invariant `ψ_\infty` as a group homomorphism
`J_\infty^{p,q} →* Multiplicative ℤ_[2]`. -/
def psiInftyHom (p q : ℕ) (hpq : Odd (p + q)) :
    JInftySubgroup p q →* Multiplicative ℤ_[2] where
  toFun g := Multiplicative.ofAdd (psiInfty p q g.1)
  map_one' := by simp [psiInfty_one p q hpq]
  map_mul' g h := by
    change Multiplicative.ofAdd (psiInfty p q (g.1 * h.1)) =
      Multiplicative.ofAdd (psiInfty p q g.1) * Multiplicative.ofAdd (psiInfty p q h.1)
    rw [← ofAdd_add, psiInfty_mul hpq g.2 h.2]

@[simp, grind =]
theorem psiInftyHom_apply (p q : ℕ) (hpq : Odd (p + q)) (g : JInftySubgroup p q) :
    psiInftyHom p q hpq g = Multiplicative.ofAdd (psiInfty p q g.1) := rfl

/-- Root-level dihedral `2`-adic invariant `Δ_\infty` as a group homomorphism
`J_\infty^{p,q} →* DihTwoAdic`. -/
def deltaInftyHom (p q : ℕ) (hpq : Odd (p + q)) :
    JInftySubgroup p q →* DihTwoAdic where
  toFun g := deltaInfty p q g.1
  map_one' := deltaInfty_one p q hpq
  map_mul' g h := deltaInfty_mul hpq g.2 h.2

@[simp, grind =]
theorem deltaInftyHom_apply (p q : ℕ) (hpq : Odd (p + q)) (g : JInftySubgroup p q) :
    deltaInftyHom p q hpq g = deltaInfty p q g.1 := rfl

/-- Left subtree self-similarity for `JInftySubgroup`: if `g ∈ J_\infty^{p,q}`, then
`leftSubInf g ∈ J_\infty^{p,q}`. -/
theorem leftSubInf_mem_JInfty {p q : ℕ} (hpq : Odd (p + q)) {g : TreeAutOp}
    (hg : g ∈ JInftySubgroup p q) : leftSubInf g ∈ JInftySubgroup p q :=
  (leftSubInf_mem_isInJInfty hpq hg).1

/-- Right subtree self-similarity for `JInftySubgroup`: if `g ∈ J_\infty^{p,q}`, then
`rightSubInf g ∈ J_\infty^{p,q}`. -/
theorem rightSubInf_mem_JInfty {p q : ℕ} (hpq : Odd (p + q)) {g : TreeAutOp}
    (hg : g ∈ JInftySubgroup p q) : rightSubInf g ∈ JInftySubgroup p q :=
  (rightSubInf_mem_isInJInfty hpq hg).1

/-- General vertex-section invariance for `JInftySubgroup`: if `g ∈ J_\infty^{p,q}`, then
`restrictInf g v ∈ J_\infty^{p,q}` for every finite binary word `v`. -/
theorem restrictInf_mem_JInfty {p q : ℕ} (hpq : Odd (p + q)) {g : TreeAutOp}
    (hg : g ∈ JInftySubgroup p q) (v : List (Fin 2)) :
    restrictInf g v ∈ JInftySubgroup p q :=
  (restrictInf_mem_isInJInfty hpq hg v).1

end JInftyDef

end Papers.arxiv_2605_14234

end
