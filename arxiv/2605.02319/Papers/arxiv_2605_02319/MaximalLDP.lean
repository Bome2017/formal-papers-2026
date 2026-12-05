module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives",
   arXiv:2605.02319 (v2), https://arxiv.org/abs/2605.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2605_02319.Defs
public import Papers.arxiv_2605_02319.PolyhedralCone

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IsLUB

/-!
# Geometric Characterization of Maximal Local Differential Privacy Channels

Convex-geometric characterization of Blackwell-maximal $\varepsilon$-LDP channels for
`arXiv:2605.02319v2`: the $\varepsilon$-LDP likelihood cone $\mathcal{K}_{X, \varepsilon}$ and
constraint matrices (Definition 12 and Lemma 7), channel Blackwell equivalences under relabeling,
zero-padding, row-splitting, and proportional row-gathering (Lemma 9), the extreme-ray row
characterization and dominance of maximal LDP channels (Proposition 8), classification of extreme
directions of $\mathcal{K}_{X, \varepsilon}$ via nonempty proper subsets (Lemma 10), the
bijection between the maximal $\varepsilon$-LDP polytope $\mathcal{S}_{X, \varepsilon}$ and
$\max(\mathcal{Q}_{X, \varepsilon}) / {\sim}$ (Definition 11 and Theorem 5), and binary
randomized response when $|X| = 2$ (Corollary 6).

## Main declarations

- `Papers.«arxiv-2605.02319».ldpCone`, `Papers.«arxiv-2605.02319».ldpConstraintIdx`,
  `Papers.«arxiv-2605.02319».ldpDiffMatrix`, `Papers.«arxiv-2605.02319».ldpFullConstraintMatrix`,
  `Papers.«arxiv-2605.02319».isEpsLDP_iff_rows_mem_ldpCone`,
  `Papers.«arxiv-2605.02319».ldpCone_eq_ofMatrix_full`,
  `Papers.«arxiv-2605.02319».ldpCone_eq_ofMatrix_diff`: the $\varepsilon$-LDP cone and its matrix
  presentations.
- `Papers.«arxiv-2605.02319».blackwellEquiv_relabel`,
  `Papers.«arxiv-2605.02319».blackwellEquiv_zeroPad`,
  `Papers.«arxiv-2605.02319».FiniteChannel.rowSplit`,
  `Papers.«arxiv-2605.02319».blackwellEquiv_rowSplit`,
  `Papers.«arxiv-2605.02319».blackwellEquiv_of_rowGather`: Blackwell equivalences for channel row
  operations.
- `Papers.«arxiv-2605.02319».exists_maxLDPChannels_blackwellDom`,
  `Papers.«arxiv-2605.02319».mem_maxLDPChannels_iff_isExtremalRayGen`,
  `Papers.«arxiv-2605.02319».mem_maxLDPChannels_iff_of_isEpsLDP`: dominating maximal LDP channels
  and geometric characterization of `maxLDPChannels`.
- `Papers.«arxiv-2605.02319».ProperSubset`, `Papers.«arxiv-2605.02319».staircaseMatrix`,
  `Papers.«arxiv-2605.02319».isExtremalRayGen_ldpCone_iff`,
  `Papers.«arxiv-2605.02319».maxLDPPolytopeSet`, `Papers.«arxiv-2605.02319».MaxLDPPolytope`,
  `Papers.«arxiv-2605.02319».extremalLDPChannel`, `Papers.«arxiv-2605.02319».MaxLDPQuotient`,
  `Papers.«arxiv-2605.02319».extremalLDPEquiv`, `Papers.«arxiv-2605.02319».binaryRRChannel`,
  `Papers.«arxiv-2605.02319».mem_maxLDPChannels_iff_blackwellEquiv_binaryRR`: staircase matrix,
  maximal LDP polytope, extremal LDP bijection, and binary randomized response.

## Source correspondence

From `2611_main_single.tex` (`arXiv:2605.02319v2`):

- Section III-B.1, Def. 12 & Lemma 7 (`\label{lem:LDP_cone}`): `ldpCone`, `ldpConstraintIdx`,
  `ldpDiffMatrix`, `ldpFullConstraintMatrix`, `isEpsLDP_iff_rows_mem_ldpCone`,
  `ldpCone_eq_ofMatrix_full`, `ldpCone_eq_ofMatrix_diff`, `salient_ldpCone`, `ldpCone_ne_bot`,
  `pos_of_mem_ldpCone_of_ne_zero`.
- Section III-B.1, Lemma 9 (`\label{lem:equiv_ch}`): `blackwellEquiv_relabel`,
  `blackwellEquiv_zeroPad`, `FiniteChannel.rowSplit`, `blackwellEquiv_rowSplit`,
  `blackwellEquiv_of_rowGather`.
- Section III-B.1, Proposition 8 (`\label{prop:max_LDP_geo}`):
  `exists_maxLDPChannels_blackwellDom`, `mem_maxLDPChannels_iff_isExtremalRayGen`,
  `mem_maxLDPChannels_iff_of_isEpsLDP`.
- Section III-B (`\label{sec:max_LDP}`) & Section III-B.2 (`\label{sec:pf_extremal}`), Def. 11,
  Theorem 5 (`\label{thm:extremal_LDP_is_max}`), Corollary 6, Lemma 10 (`\label{lem:ext_ray_LDP}`):
  `ProperSubset`, `staircaseMatrix`, `isExtremalRayGen_ldpCone_iff`,
  `eq_and_eq_of_smul_staircaseMatrix_eq`, `maxLDPPolytopeSet`, `MaxLDPPolytope`,
  `extremalLDPChannel`, `extremalLDPEquiv`, `binaryRRChannel`,
  `mem_maxLDPChannels_iff_blackwellEquiv_binaryRR`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_02319

open scoped BigOperators Matrix

universe u

/-! ### 1. The $\varepsilon$-LDP likelihood cone and constraint matrices (Def. 12 & Lemma 7) -/

/-- **Definition 12**: the $\varepsilon$-LDP cone $\mathcal{K}_{X, \varepsilon} =
\{v \in \mathbb{R}_+^X \mid \forall x, x' \in X,\; e^\varepsilon v_x - v_{x'} \ge 0\}$. -/
def ldpCone (X : Type u) (ε : ℝ) : PointedCone ℝ (X → ℝ) where
  carrier := {v : X → ℝ | (∀ x, 0 ≤ v x) ∧ ∀ x x' : X, 0 ≤ Real.exp ε * v x - v x'}
  zero_mem' := ⟨fun _ ↦ le_rfl, fun _ _ ↦ by simp⟩
  add_mem' {u w} hu hw :=
    ⟨fun x ↦ add_nonneg (hu.1 x) (hw.1 x), fun x x' ↦ by
      simp only [Pi.add_apply]; linarith [hu.2 x x', hw.2 x x']⟩
  smul_mem' c v hv :=
    ⟨fun x ↦ mul_nonneg c.2 (hv.1 x), fun x x' ↦ by
      change 0 ≤ Real.exp ε * (c.1 * v x) - c.1 * v x'
      have hEq : Real.exp ε * (c.1 * v x) - c.1 * v x' = c.1 * (Real.exp ε * v x - v x') := by ring
      exact hEq ▸ mul_nonneg c.2 (hv.2 x x')⟩

/-- Definitional carrier identity for `ldpCone`. -/
theorem ldpCone_def (X : Type u) (ε : ℝ) :
    (ldpCone X ε : Set (X → ℝ)) =
      {v : X → ℝ | (∀ x, 0 ≤ v x) ∧ ∀ x x' : X, 0 ≤ Real.exp ε * v x - v x'} := by rfl

@[simp, grind =] theorem mem_ldpCone_iff {X : Type u} {ε : ℝ} {v : X → ℝ} :
    v ∈ ldpCone X ε ↔ (∀ x, 0 ≤ v x) ∧ ∀ x x' : X, 0 ≤ Real.exp ε * v x - v x' := by rfl

/-- Off-diagonal index set $\mathcal{I}_X = \{(z, z') \in X \times X \mid z \ne z'\}$. -/
abbrev ldpConstraintIdx (X : Type u) : Type u := {p : X × X // p.1 ≠ p.2}

/-- Pairwise privacy-ratio constraint matrix $T_{X, \varepsilon} \in \mathbb{R}^{\mathcal{I}_X
\times X}$ with $(T_{X, \varepsilon})_{(z, z'), x} = e^\varepsilon$ if $x = z$, $-1$ if $x = z'$,
and $0$ otherwise (Eq. `\label{eq:LDP_const_mat}`). -/
noncomputable def ldpDiffMatrix (X : Type u) (ε : ℝ) :
    Matrix (ldpConstraintIdx X) X ℝ :=
  let _ := Classical.decEq X
  Matrix.of fun p x ↦ if x = p.1.1 then Real.exp ε else if x = p.1.2 then -1 else 0

/-- Full constraint matrix $T_{X, \varepsilon} \oplus I_{X \times X} \in
\mathbb{R}^{(\mathcal{I}_X \oplus X) \times X}$ cutting out `ldpCone X ε` for all
$\varepsilon \ge 0$. -/
noncomputable def ldpFullConstraintMatrix (X : Type u) (ε : ℝ) :
    Matrix (ldpConstraintIdx X ⊕ X) X ℝ :=
  let _ := Classical.decEq X
  Matrix.of fun idx x ↦
    match idx with
    | Sum.inl p => ldpDiffMatrix X ε p x
    | Sum.inr z => if z = x then 1 else 0

@[simp] private lemma ldpDiffMatrix_mulVec_apply {X : Type u} [Fintype X] (ε : ℝ) (v : X → ℝ)
    (p : ldpConstraintIdx X) :
    (ldpDiffMatrix X ε *ᵥ v) p = Real.exp ε * v p.1.1 - v p.1.2 := by
  classical
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ p.1.1)]
  have h2 : p.1.2 ∈ (Finset.univ : Finset X).erase p.1.1 :=
    Finset.mem_erase.mpr ⟨p.2.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ h2]
  have hrest : ∑ x ∈ ((Finset.univ : Finset X).erase p.1.1).erase p.1.2,
      ldpDiffMatrix X ε p x * v x = 0 := Finset.sum_eq_zero fun x hx ↦ by
    have hx2 : x ≠ p.1.2 := (Finset.mem_erase.mp hx).1
    have hx1 : x ≠ p.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [ldpDiffMatrix, hx1, hx2]
  rw [hrest, add_zero]
  simp [ldpDiffMatrix, p.2.symm]; ring

private lemma ldpFullConstraintMatrix_mulVec_inl {X : Type u} [Fintype X] (ε : ℝ) (v : X → ℝ)
    (p : ldpConstraintIdx X) :
    (ldpFullConstraintMatrix X ε *ᵥ v) (Sum.inl p) = Real.exp ε * v p.1.1 - v p.1.2 :=
  ldpDiffMatrix_mulVec_apply ε v p

private lemma ldpFullConstraintMatrix_mulVec_inr {X : Type u} [Fintype X] (ε : ℝ) (v : X → ℝ)
    (z : X) : (ldpFullConstraintMatrix X ε *ᵥ v) (Sum.inr z) = v z := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single z]
  · simp [ldpFullConstraintMatrix]
  · intro x hxz; simp [ldpFullConstraintMatrix, hxz.symm]

/-- **Lemma 7(a)** (`\label{lem:LDP_cone}`): a finite-output channel $Q$ is $\varepsilon$-LDP if
and only if every row $Q_{y, *}$ lies in `ldpCone X ε`. -/
theorem isEpsLDP_iff_rows_mem_ldpCone {X : Type u} {ε : ℝ} (Q : FiniteChannel X) :
    Q.IsEpsLDP ε ↔ ∀ y : Q.Out, Q.matrix y ∈ ldpCone X ε := by
  simp only [FiniteChannel.isEpsLDP_iff, mem_ldpCone_iff]
  exact ⟨fun h y ↦ ⟨fun x ↦ Q.nonneg y x, fun x x' ↦ h x x' y⟩, fun h x x' y ↦ (h y).2 x x'⟩

/-- **Lemma 7(b)** (`\label{lem:LDP_cone}`): for $\varepsilon \ge 0$, `ldpCone X ε` coincides with
`PointedCone.comap (ldpFullConstraintMatrix X ε).mulVecLin (PointedCone.positive ℝ _)`. -/
theorem ldpCone_eq_ofMatrix_full {X : Type u} [Fintype X] {ε : ℝ} (hε : 0 ≤ ε) :
    ldpCone X ε =
      PointedCone.comap (ldpFullConstraintMatrix X ε).mulVecLin
        (PointedCone.positive ℝ ((ldpConstraintIdx X ⊕ X) → ℝ)) := by
  ext v
  rw [mem_ldpCone_iff, mem_comap_positive_iff, Sum.forall]
  simp_rw [ldpFullConstraintMatrix_mulVec_inl, ldpFullConstraintMatrix_mulVec_inr]
  refine ⟨fun ⟨hnn, hdiff⟩ ↦ ⟨fun p ↦ hdiff p.1.1 p.1.2, hnn⟩, fun ⟨hdiff, hnn⟩ ↦ ⟨hnn, ?_⟩⟩
  intro x x'
  by_cases hxx' : x = x'
  · subst hxx'; nlinarith [Real.one_le_exp hε, hnn x]
  · exact hdiff ⟨(x, x'), hxx'⟩

/-- For $\varepsilon > 0$ on a nontrivial alphabet $X$, the nonnegativity constraints $v \ge 0$ are
implied by the off-diagonal privacy constraints:
`ldpCone X ε = PointedCone.comap (ldpDiffMatrix X ε).mulVecLin (PointedCone.positive ℝ _)`. -/
theorem ldpCone_eq_ofMatrix_diff {X : Type u} [Fintype X] [Nontrivial X] {ε : ℝ} (hε : 0 < ε) :
    ldpCone X ε =
      PointedCone.comap (ldpDiffMatrix X ε).mulVecLin
        (PointedCone.positive ℝ (ldpConstraintIdx X → ℝ)) := by
  ext v
  rw [mem_ldpCone_iff, mem_comap_positive_iff]
  simp_rw [ldpDiffMatrix_mulVec_apply]
  refine ⟨fun ⟨_, hdiff⟩ p ↦ hdiff p.1.1 p.1.2, fun hdiff ↦ ?_⟩
  have hexp : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hnn : ∀ x : X, 0 ≤ v x := fun x ↦ by
    obtain ⟨x', hx'⟩ := exists_ne x
    have h1 := hdiff ⟨(x, x'), hx'.symm⟩
    have h2 := hdiff ⟨(x', x), hx'⟩
    dsimp only at h1 h2
    have hprod : 0 ≤ (Real.exp ε * Real.exp ε - 1) * v x := by
      have hlin : (Real.exp ε * Real.exp ε - 1) * v x =
          Real.exp ε * (Real.exp ε * v x - v x') + (Real.exp ε * v x' - v x) := by ring
      exact hlin ▸ add_nonneg (mul_nonneg (Real.exp_pos ε).le h1) h2
    have hpos : 0 < Real.exp ε * Real.exp ε - 1 := by nlinarith
    nlinarith
  refine ⟨hnn, fun x x' ↦ ?_⟩
  by_cases hxx' : x = x'
  · subst hxx'; nlinarith [hnn x]
  · exact hdiff ⟨(x, x'), hxx'⟩

/-- **Lemma 7(c)** (`\label{lem:LDP_cone}`): `ldpCone X ε` is salient (pointed). -/
theorem salient_ldpCone {X : Type u} (ε : ℝ) :
    ((ldpCone X ε : PointedCone ℝ (X → ℝ)) : ConvexCone ℝ (X → ℝ)).Salient := fun _ hv hne hnv ↦
  hne <| funext fun x ↦
    le_antisymm (neg_nonneg.mp ((mem_ldpCone_iff.mp hnv).1 x)) ((mem_ldpCone_iff.mp hv).1 x)

/-- **Lemma 7(d)** (`\label{lem:LDP_cone}`): on a nonempty alphabet $X$ with $\varepsilon \ge 0$,
`ldpCone X ε` is nontrivial ($\ne \perp$). -/
theorem ldpCone_ne_bot {X : Type u} [Nonempty X] {ε : ℝ} (hε : 0 ≤ ε) :
    ldpCone X ε ≠ ⊥ := fun hbot ↦ by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hone : (1 : X → ℝ) ∈ ldpCone X ε := mem_ldpCone_iff.mpr
    ⟨fun _ ↦ zero_le_one, fun _ _ ↦ by simp only [Pi.one_apply]; linarith [Real.one_le_exp hε]⟩
  rw [hbot, Submodule.mem_bot] at hone
  exact one_ne_zero (congrFun hone x₀)

/-- Every nonzero vector in `ldpCone X ε` has strictly positive coordinates. -/
theorem pos_of_mem_ldpCone_of_ne_zero {X : Type u} {ε : ℝ} {v : X → ℝ}
    (hv : v ∈ ldpCone X ε) (hne : v ≠ 0) (x : X) : 0 < v x := by
  obtain ⟨hnn, hdiff⟩ := mem_ldpCone_iff.mp hv
  obtain ⟨x', hx'⟩ : ∃ x' : X, v x' ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hx'_pos : 0 < v x' := lt_of_le_of_ne (hnn x') hx'.symm
  exact pos_of_mul_pos_right (lt_of_lt_of_le hx'_pos (sub_nonneg.mp (hdiff x x')))
    (Real.exp_pos ε).le

/-! ### 3. Channel Blackwell equivalences and proportional row gathering (Lemma 9) -/

private lemma blackwellDom_mk {X : Type u} {Q₂ Q₁ : FiniteChannel X}
    {Y₂ Y₁ : Type u} [inst₂ : Fintype Y₂] [inst₁ : Fintype Y₁]
    (h₂ : Q₂.Out = Y₂) (h₁ : Q₁.Out = Y₁)
    (W : Matrix Y₂ Y₁ ℝ)
    (hW_nn : ∀ y₂ y₁, 0 ≤ W y₂ y₁)
    (hW_col : ∀ y₁ : Y₁, ∑ y₂ : Y₂, W y₂ y₁ = 1)
    (hW_mul : ∀ (y₂ : Y₂) (x : X),
      Q₂.matrix (Eq.mp h₂.symm y₂) x = ∑ y₁ : Y₁, W y₂ y₁ * Q₁.matrix (Eq.mp h₁.symm y₁) x) :
    BlackwellDom Q₂ Q₁ := by
  cases h₂; cases h₁
  cases Subsingleton.elim inst₂ (instFintypeFiniteChannelOut Q₂)
  cases Subsingleton.elim inst₁ (instFintypeFiniteChannelOut Q₁)
  refine blackwellDom_iff.mpr ⟨W, isChannelMatrix_iff.mpr ⟨hW_nn, hW_col⟩, ?_⟩
  ext y₂ x
  rw [Matrix.mul_apply]
  exact hW_mul y₂ x

/-- **Lemma 9(1)** (`\label{lem:equiv_ch}`): relabeling the output alphabet along an equivalence
`e : Q.Out ≃ Y` yields a Blackwell-equivalent channel. -/
theorem blackwellEquiv_relabel {X : Type u} (Q : FiniteChannel X) {Y : Type u} [Fintype Y]
    (e : Q.Out ≃ Y) : BlackwellEquiv Q (Q.relabel e) := by
  classical
  refine blackwellEquiv_iff.mpr ⟨?_, ?_⟩
  · refine blackwellDom_mk (Y₂ := Q.Out) (Y₁ := Y) rfl rfl
      (Matrix.of fun y₁ y₂ ↦ if y₂ = e y₁ then 1 else 0)
      (fun y₁ y₂ ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num)
      (fun y₂ ↦ ?_) (fun y₁ x ↦ ?_)
    · rw [Fintype.sum_eq_single (e.symm y₂) fun y₁ hy₁ ↦ by
        have hne : y₂ ≠ e y₁ := fun h ↦
          hy₁ ((congrArg e.symm h).trans (e.symm_apply_apply y₁)).symm
        simp [hne]]
      simp
    · change Q.matrix y₁ x = ∑ y₂ : Y, _ * (Q.relabel e).matrix y₂ x
      rw [Fintype.sum_eq_single (e y₁) fun y₂ hy₂ ↦ by simp [hy₂]]
      simp
  · refine blackwellDom_mk (Y₂ := Y) (Y₁ := Q.Out) rfl rfl
      (Matrix.of fun y₂ y₁ ↦ if y₁ = e.symm y₂ then 1 else 0)
      (fun y₂ y₁ ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num)
      (fun y₁ ↦ ?_) (fun y₂ x ↦ ?_)
    · rw [Fintype.sum_eq_single (e y₁) fun y₂ hy₂ ↦ by
        have hne : y₁ ≠ e.symm y₂ := fun h ↦ hy₂ (by simp [h])
        simp [hne]]
      simp
    · change (Q.relabel e).matrix y₂ x = ∑ y₁ : Q.Out, _ * Q.matrix y₁ x
      rw [Fintype.sum_eq_single (e.symm y₂) fun y₁ hy₁ ↦ by simp [hy₁]]
      simp

/-- **Lemma 9(2)** (`\label{lem:equiv_ch}`): appending all-zero rows `Q.zeroPad` preserves
Blackwell equivalence when the input alphabet $X$ is nonempty. -/
theorem blackwellEquiv_zeroPad {X Y : Type u} [Fintype Y] [Nonempty X] (Q : FiniteChannel X) :
    BlackwellEquiv (Q.zeroPad (Y := Y)) Q := by
  classical
  obtain ⟨y₀⟩ := Q.nonempty_out
  refine blackwellEquiv_iff.mpr ⟨?_, ?_⟩
  · refine blackwellDom_mk (Y₂ := Q.Out ⊕ Y) (Y₁ := Q.Out) rfl rfl
      (Matrix.of fun z y ↦ match z with | Sum.inl y' => if y' = y then 1 else 0 | Sum.inr _ => 0)
      (fun z y ↦ by
        simp only [Matrix.of_apply]
        rcases z with _ | _ <;> dsimp only
        · split_ifs <;> norm_num
        · norm_num)
      (fun y ↦ by simp only [Matrix.of_apply]; rw [Fintype.sum_sum_type]; simp)
      (fun z x ↦ ?_)
    simp only [Matrix.of_apply]
    rcases z with y' | y'
    · change (Q.zeroPad (Y := Y)).matrix (Sum.inl y') x = _
      rw [FiniteChannel.zeroPad_matrix_inl,
        Fintype.sum_eq_single y' fun y hy ↦ by simp [hy.symm]]
      simp
    · change (Q.zeroPad (Y := Y)).matrix (Sum.inr y') x = _
      rw [FiniteChannel.zeroPad_matrix_inr]; simp
  · refine blackwellDom_mk (Y₂ := Q.Out) (Y₁ := Q.Out ⊕ Y) rfl rfl
      (Matrix.of fun y z ↦ match z with
        | Sum.inl y' => if y = y' then 1 else 0
        | Sum.inr _ => if y = y₀ then 1 else 0)
      (fun y z ↦ by
        simp only [Matrix.of_apply]
        rcases z with _ | _ <;> dsimp only <;> split_ifs <;> norm_num)
      (fun z ↦ by simp only [Matrix.of_apply]; rcases z with _ | _ <;> simp)
      (fun y x ↦ by
        change Q.matrix y x = ∑ z : Q.Out ⊕ Y, _ * (Q.zeroPad (Y := Y)).matrix z x
        simp only [Matrix.of_apply]
        rw [Fintype.sum_sum_type]
        simp)

/-- **Lemma 9(3) construction** (`\label{lem:equiv_ch}`): split row $y_0$ of $Q$ into
$t Q_{y_0, *}$ and $(1 - t) Q_{y_0, *}$ for $t \in [0, 1]$. -/
@[expose] noncomputable def FiniteChannel.rowSplit {X : Type u} (Q : FiniteChannel X) (y₀ : Q.Out)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : FiniteChannel X :=
  let _ := Classical.decEq Q.Out
  { Out := {y : Q.Out // y ≠ y₀} ⊕ Bool
    matrix := Matrix.of fun z x ↦
      match z with
      | Sum.inl y => Q.matrix y.1 x
      | Sum.inr true => t * Q.matrix y₀ x
      | Sum.inr false => (1 - t) * Q.matrix y₀ x
    nonneg := fun z x ↦ by
      cases z with
      | inl y => exact Q.nonneg y.1 x
      | inr b =>
        cases b
        · exact mul_nonneg (sub_nonneg.mpr ht₁) (Q.nonneg y₀ x)
        · exact mul_nonneg ht₀ (Q.nonneg y₀ x)
    col_sum := fun x ↦ by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [Matrix.of_apply]
      have hsub : ∑ y : {y : Q.Out // y ≠ y₀}, Q.matrix y.1 x =
          ∑ y ∈ (Finset.univ : Finset Q.Out).erase y₀, Q.matrix y x := by
        simpa [Finset.filter_ne'] using
          (Finset.sum_subtype ((Finset.univ : Finset Q.Out).erase y₀)
            (fun y ↦ by simp [eq_comm]) (fun y ↦ Q.matrix y x)).symm
      rw [hsub]
      linarith [Finset.add_sum_erase (Finset.univ : Finset Q.Out)
        (fun y ↦ Q.matrix y x) (Finset.mem_univ y₀), Q.col_sum x] }

@[simp, grind =] theorem FiniteChannel.rowSplit_out {X : Type u} (Q : FiniteChannel X) (y₀ : Q.Out)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (Q.rowSplit y₀ ht₀ ht₁).Out = ({y : Q.Out // y ≠ y₀} ⊕ Bool) := by rfl

@[simp, grind =] theorem FiniteChannel.rowSplit_matrix_inl {X : Type u} (Q : FiniteChannel X)
    (y₀ : Q.Out) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (y : {y : Q.Out // y ≠ y₀}) (x : X) :
    (Q.rowSplit y₀ ht₀ ht₁).matrix (Sum.inl y) x = Q.matrix y.1 x := by rfl

@[simp, grind =] theorem FiniteChannel.rowSplit_matrix_inr_true {X : Type u} (Q : FiniteChannel X)
    (y₀ : Q.Out) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (x : X) :
    (Q.rowSplit y₀ ht₀ ht₁).matrix (Sum.inr true) x = t * Q.matrix y₀ x := by rfl

@[simp, grind =] theorem FiniteChannel.rowSplit_matrix_inr_false {X : Type u} (Q : FiniteChannel X)
    (y₀ : Q.Out) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (x : X) :
    (Q.rowSplit y₀ ht₀ ht₁).matrix (Sum.inr false) x = (1 - t) * Q.matrix y₀ x := by rfl

/-- **Lemma 9(3)** (`\label{lem:equiv_ch}`): splitting a row $y_0$ of $Q$ into $t Q_{y_0, *}$ and
$(1 - t) Q_{y_0, *}$ yields a Blackwell-equivalent channel. -/
theorem blackwellEquiv_rowSplit {X : Type u} (Q : FiniteChannel X) (y₀ : Q.Out)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    BlackwellEquiv Q (Q.rowSplit y₀ ht₀ ht₁) := by
  classical
  refine blackwellEquiv_iff.mpr ⟨?_, ?_⟩
  · refine blackwellDom_mk (Y₂ := Q.Out) (Y₁ := {y : Q.Out // y ≠ y₀} ⊕ Bool) rfl rfl
      (Matrix.of fun y z ↦ match z with
        | Sum.inl y' => if y = y'.1 then 1 else 0
        | Sum.inr _ => if y = y₀ then 1 else 0)
      (fun y z ↦ by
        simp only [Matrix.of_apply]
        rcases z with _ | _ <;> dsimp only <;> split_ifs <;> norm_num)
      (fun z ↦ by simp only [Matrix.of_apply]; rcases z with _ | _ <;> simp)
      (fun y x ↦ ?_)
    change Q.matrix y x =
      ∑ z : {y : Q.Out // y ≠ y₀} ⊕ Bool, _ * (Q.rowSplit y₀ ht₀ ht₁).matrix z x
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    by_cases hy : y = y₀
    · subst hy
      have h0 : ∑ y' : {y' : Q.Out // y' ≠ y},
          (if y = y'.1 then (1 : ℝ) else 0) * Q.matrix y'.1 x = 0 :=
        Finset.sum_eq_zero fun y' _ ↦ by simp [y'.2.symm]
      simp only [FiniteChannel.rowSplit_matrix_inl, FiniteChannel.rowSplit_matrix_inr_true,
        FiniteChannel.rowSplit_matrix_inr_false, Matrix.of_apply, ↓reduceIte, one_mul]
      rw [h0, zero_add]; ring
    · rw [Fintype.sum_eq_single ⟨y, hy⟩ fun y' hy' ↦ by
        simp [show y ≠ y'.1 from fun h ↦ hy' (Subtype.ext h.symm)]]
      simp [hy]
  · refine blackwellDom_mk (Y₂ := {y : Q.Out // y ≠ y₀} ⊕ Bool) (Y₁ := Q.Out) rfl rfl
      (Matrix.of fun z y ↦ match z with
        | Sum.inl y' => if y'.1 = y then 1 else 0
        | Sum.inr true => if y₀ = y then t else 0
        | Sum.inr false => if y₀ = y then 1 - t else 0)
      (fun z y ↦ by
        simp only [Matrix.of_apply]
        rcases z with _ | b
        · dsimp only; split_ifs <;> norm_num
        · cases b <;> dsimp only <;> split_ifs <;> linarith)
      (fun y ↦ ?_) (fun z x ↦ ?_)
    · rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [Matrix.of_apply]
      by_cases hy : y = y₀
      · subst hy
        have h0 : ∑ y' : {y' : Q.Out // y' ≠ y}, (if y'.1 = y then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun y' _ ↦ by simp [y'.2]
        rw [h0]; simp
      · rw [Fintype.sum_eq_single ⟨y, hy⟩ fun y' hy' ↦ by
          simp [show y'.1 ≠ y from fun h ↦ hy' (Subtype.ext h)]]
        simp [Ne.symm hy]
    · change (Q.rowSplit y₀ ht₀ ht₁).matrix z x = ∑ y : Q.Out, _ * Q.matrix y x
      simp only [Matrix.of_apply]
      rcases z with y' | b
      · rw [FiniteChannel.rowSplit_matrix_inl,
          Fintype.sum_eq_single y'.1 fun y hy ↦ by simp [hy.symm]]
        simp
      · cases b <;>
        · rw [Fintype.sum_eq_single y₀ fun y hy ↦ by simp [hy.symm]]
          simp

/-- **Proportional row-gathering equivalence**: if every row of $Q$ has the form
$Q_{y, *} = \alpha_y v_{\mathrm{idx}(y)}$ with $\alpha_y \ge 0$ and each row $j \in P.\mathrm{Out}$
of $P$ pools the total weight $\sum_{\mathrm{idx}(y) = j} \alpha_y$ along $v_j$, then $Q$ and $P$
are Blackwell-equivalent. -/
theorem blackwellEquiv_of_rowGather {X : Type u} [Nonempty X] (Q P : FiniteChannel X)
    (v : P.Out → X → ℝ) (idx : Q.Out → P.Out) (α : Q.Out → ℝ)
    (hα : ∀ y, 0 ≤ α y)
    (hQ : ∀ y : Q.Out, Q.matrix y = α y • v (idx y))
    (hP : ∀ j : P.Out, P.matrix j = (∑ y : Q.Out, (idx ⁻¹' {j}).indicator α y) • v j) :
    BlackwellEquiv Q P := by
  classical
  obtain ⟨y₀⟩ := Q.nonempty_out
  let β : P.Out → ℝ := fun j ↦ ∑ y : Q.Out, (idx ⁻¹' {j}).indicator α y
  have hβ_eq : ∀ j : P.Out, β j = ∑ y ∈ Finset.univ.filter (fun y ↦ idx y = j), α y := fun j ↦ by
    simp [β, Set.indicator_apply, Finset.sum_filter]
  have hβ_nn : ∀ j : P.Out, 0 ≤ β j := fun j ↦ by
    rw [hβ_eq j]; exact Finset.sum_nonneg fun y _ ↦ hα y
  have hα_le_β : ∀ y : Q.Out, α y ≤ β (idx y) := fun y ↦ by
    rw [hβ_eq (idx y)]
    exact Finset.single_le_sum (fun y' _ ↦ hα y') (Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩)
  refine blackwellEquiv_iff.mpr ⟨?_, ?_⟩
  · refine blackwellDom_iff.mpr ⟨Matrix.of fun y j ↦
      if β j = 0 then (if y = y₀ then 1 else 0)
      else (if idx y = j then α y / β j else 0), ?_, ?_⟩
    · refine isChannelMatrix_iff.mpr ⟨fun y j ↦ ?_, fun j ↦ ?_⟩
      · simp only [Matrix.of_apply]
        split_ifs
        · exact zero_le_one
        · exact le_rfl
        · exact div_nonneg (hα y) (hβ_nn j)
        · exact le_rfl
      · simp only [Matrix.of_apply]
        by_cases h0 : β j = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          rw [← Finset.sum_filter, ← Finset.sum_div, ← hβ_eq j, div_self h0]
    · ext y x
      rw [Matrix.mul_apply]
      by_cases h0 : β (idx y) = 0
      · have hα0 : α y = 0 := le_antisymm ((hα_le_β y).trans h0.le) (hα y)
        rw [show Q.matrix y x = 0 by simp [hQ y, hα0]]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [Matrix.of_apply]
        by_cases hβj : β j = 0
        · have hPj : P.matrix j x = 0 := by simpa [β, hβj] using congrFun (hP j) x
          simp [hPj]
        · simp [hβj, show idx y ≠ j from fun h ↦ hβj (h ▸ h0)]
      · rw [Fintype.sum_eq_single (idx y) fun j hj ↦ by
          simp only [Matrix.of_apply]
          by_cases hβj : β j = 0
          · have hPj : P.matrix j x = 0 := by simpa [β, hβj] using congrFun (hP j) x
            simp [hPj]
          · simp [hβj, hj.symm]]
        have hPidx := congrFun (hP (idx y)) x
        have hQidx := congrFun (hQ y) x
        simp only [Pi.smul_apply, smul_eq_mul] at hPidx hQidx
        simp only [Matrix.of_apply, h0, ↓reduceIte, hPidx, hQidx]
        change α y * v (idx y) x = α y / β (idx y) * (β (idx y) * v (idx y) x)
        rw [← mul_assoc, div_mul_cancel₀ _ h0]
  · refine blackwellDom_iff.mpr ⟨Matrix.of fun j y ↦ if idx y = j then 1 else 0, ?_, ?_⟩
    · exact isChannelMatrix_iff.mpr
        ⟨fun j y ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num, fun y ↦ by simp⟩
    · ext j x
      have hPj := congrFun (hP j) x
      simp only [Pi.smul_apply, smul_eq_mul] at hPj
      change P.matrix j x = _
      rw [hPj, show (∑ y : Q.Out, (idx ⁻¹' {j}).indicator α y) = β j from rfl, hβ_eq j,
        Matrix.mul_apply, Finset.sum_mul]
      simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      simpa [(Finset.mem_filter.mp hy).2] using (congrFun (hQ y) x).symm

/-! ### 4. Geometric characterization of maximal LDP channels (Proposition 8) -/

private lemma mul_row_eq_sum_smul {Z Y X : Type*} [Fintype Y]
    (W : Matrix Z Y ℝ) (Q : Matrix Y X ℝ) (z : Z) :
    (W * Q) z = ∑ y : Y, W z y • Q y := by
  ext x; simp [Matrix.mul_apply, Finset.sum_apply]

private lemma exists_pos_smul_of_mem_ray {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v w : V} (hw_ne : w ≠ 0) (hw : w ∈ (ℝ ∙₊ v)) :
    ∃ r : ℝ, 0 < r ∧ w = r • v := by
  obtain ⟨r, hr_nn, hrv⟩ := PointedCone.mem_hull_singleton.mp hw
  exact ⟨r, lt_of_le_of_ne hr_nn fun hr0 ↦ hw_ne (by simp [← hrv, ← hr0]), hrv.symm⟩

private lemma exists_pos_weight_of_col_sum {Z Y : Type*} [Fintype Z] {W : Matrix Z Y ℝ}
    (hW : IsChannelMatrix W) (y : Y) : ∃ z : Z, 0 < W z y := by
  by_contra hall; push Not at hall
  have h0 : ∀ z : Z, W z y = 0 := fun z ↦ le_antisymm (hall z) (hW.nonneg z y)
  simpa [h0] using hW.col_sum y

private lemma row_ne_zero_of_pos_weight {Z Y X : Type*} [Fintype Z] [Fintype Y]
    {W : Matrix Z Y ℝ} {Q : Matrix Y X ℝ} (hW : IsChannelMatrix W) (hQ : ∀ y x, 0 ≤ Q y x)
    {z : Z} {y : Y} (hWzy : 0 < W z y) (hQy : Q y ≠ 0) : (W * Q) z ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x : X, Q y x ≠ 0 := by
    by_contra hall; push Not at hall; exact hQy (funext hall)
  have hx₀_pos : 0 < Q y x₀ := lt_of_le_of_ne (hQ y x₀) hx₀.symm
  intro hz0
  have hval : (W * Q) z x₀ = 0 := congrFun hz0 x₀
  rw [Matrix.mul_apply] at hval
  have hle : W z y * Q y x₀ ≤ ∑ y' : Y, W z y' * Q y' x₀ :=
    Finset.single_le_sum (fun y' _ ↦ mul_nonneg (hW.nonneg z y') (hQ y' x₀)) (Finset.mem_univ y)
  linarith [mul_pos hWzy hx₀_pos]

private lemma mem_maxLDPChannels_of_rows_isExtremalRayGen {X : Type u} [Finite X] [Nonempty X]
    {ε : ℝ} (hε : 0 ≤ ε) {Q : FiniteChannel X} (hQ_ldp : Q.IsEpsLDP ε)
    (hQ_ext : ∀ y : Q.Out, Q.matrix y ≠ 0 → (ℝ ∙₊ Q.matrix y).IsFaceOf (ldpCone X ε)) :
    Q ∈ maxLDPChannels X ε := by
  classical
  cases nonempty_fintype X
  have hC_eq := ldpCone_eq_ofMatrix_full (X := X) hε
  have hsal_mat :
      ((PointedCone.comap (ldpFullConstraintMatrix X ε).mulVecLin
        (PointedCone.positive ℝ ((ldpConstraintIdx X ⊕ X) → ℝ)) :
          PointedCone ℝ (X → ℝ)) : ConvexCone ℝ (X → ℝ)).Salient :=
    hC_eq ▸ salient_ldpCone ε
  have hfin : {R : PointedCone ℝ (X → ℝ) |
      ∃ v : X → ℝ, v ≠ 0 ∧ R = (ℝ ∙₊ v) ∧ (ℝ ∙₊ v).IsFaceOf (ldpCone X ε)}.Finite :=
    hC_eq.symm ▸ (polyhedralCone_caratheodory hsal_mat).1
  let J : Type u :=
    {R : PointedCone ℝ (X → ℝ) //
      ∃ v : X → ℝ, v ≠ 0 ∧ R = (ℝ ∙₊ v) ∧ (ℝ ∙₊ v).IsFaceOf (ldpCone X ε)}
  let _ : Fintype J := hfin.fintype
  obtain ⟨v₀, hv₀_ne, hv₀_face⟩ :=
    exists_extremalRayGen_of_comap_ne_bot hsal_mat (hC_eq ▸ ldpCone_ne_bot hε)
  let j₀ : J := ⟨ℝ ∙₊ v₀, v₀, hv₀_ne, rfl, hC_eq.symm ▸ hv₀_face⟩
  let v : J → X → ℝ := fun j ↦ j.2.choose
  have hv_ray : ∀ j : J, j.1 = (ℝ ∙₊ v j) := fun j ↦ j.2.choose_spec.2.1
  let gatherRow : ∀ (B : FiniteChannel X), J → X → ℝ := fun B j x ↦
    ∑ y ∈ Finset.univ.filter (fun y : B.Out ↦ B.matrix y ≠ 0 ∧ (ℝ ∙₊ B.matrix y) = j.1),
      B.matrix y x
  have hex_decomp : ∀ (B : FiniteChannel X),
      (∀ y : B.Out, B.matrix y ≠ 0 → (ℝ ∙₊ B.matrix y).IsFaceOf (ldpCone X ε)) →
      ∃ (idx : B.Out → J) (α : B.Out → ℝ), (∀ y, 0 ≤ α y) ∧ (∀ y, B.matrix y = α y • v (idx y)) ∧
        ∀ j : J, (∑ y : B.Out, (idx ⁻¹' {j}).indicator α y) • v j = gatherRow B j := by
    intro B hB_ext
    let idx : B.Out → J := fun y ↦
      if hy : B.matrix y ≠ 0 then ⟨ℝ ∙₊ B.matrix y, B.matrix y, hy, rfl, hB_ext y hy⟩ else j₀
    have hidx_pos : ∀ (y : B.Out) (hy : B.matrix y ≠ 0),
        idx y = ⟨ℝ ∙₊ B.matrix y, B.matrix y, hy, rfl, hB_ext y hy⟩ := fun y hy ↦ by
      dsimp only [idx]; split_ifs; rfl
    have hmem : ∀ y : B.Out, B.matrix y ∈ (ℝ ∙₊ v (idx y)) := fun y ↦ by
      rw [← hv_ray (idx y)]
      by_cases hy : B.matrix y = 0
      · rw [hy]; exact (idx y).1.zero_mem
      · rw [hidx_pos y hy]; exact PointedCone.subset_hull (Set.mem_singleton _)
    choose α hα_nn hα_eq using fun y ↦ PointedCone.mem_hull_singleton.mp (hmem y)
    let α' : B.Out → ℝ := fun y ↦ if B.matrix y = 0 then 0 else α y
    have hα'_nn : ∀ y, 0 ≤ α' y := fun y ↦ by
      dsimp [α']; split_ifs <;> [exact le_rfl; exact hα_nn y]
    have hα'_row : ∀ y, B.matrix y = α' y • v (idx y) := fun y ↦ by
      dsimp [α']; split_ifs with h0
      · simp [h0]
      · exact (hα_eq y).symm
    refine ⟨idx, α', hα'_nn, hα'_row, fun j ↦ ?_⟩
    ext x
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ite_mul, zero_mul, gatherRow]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy0 : B.matrix y = 0
    · dsimp only [α']
      simp only [hy0, ↓reduceIte, zero_mul, ite_self, ne_eq, not_true_eq_false, false_and]
    · have hrow := congrFun (hα'_row y) x
      simp only [Pi.smul_apply, smul_eq_mul] at hrow
      have hiff : (B.matrix y ≠ 0 ∧ (ℝ ∙₊ B.matrix y) = j.1) ↔ idx y = j := by
        rw [hidx_pos y hy0, Subtype.ext_iff]; simp [hy0]
      simp only [hiff]
      split_ifs with hj
      · rw [← hj, hrow]
      · rfl
  obtain ⟨idxQ, αQ, hαQ_nn, hQ_row, hQ_gather⟩ := hex_decomp Q hQ_ext
  let M_P : Matrix J X ℝ := Matrix.of fun j x ↦ gatherRow Q j x
  have hM_P : IsChannelMatrix M_P := isChannelMatrix_iff.mpr
    ⟨fun j x ↦ by
      dsimp [M_P, gatherRow]
      exact Finset.sum_nonneg fun y _ ↦ Q.nonneg y x,
     fun x ↦ by
      have hpart : ∑ j : J, M_P j x =
          ∑ j : J, ∑ y ∈ Finset.univ.filter (fun y ↦ idxQ y = j), Q.matrix y x := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hgj := congrFun (hQ_gather j) x
        dsimp [M_P]
        rw [← hgj]
        simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
          ← Finset.sum_filter, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y hy ↦ by
          simpa [(Finset.mem_filter.mp hy).2] using (congrFun (hQ_row y) x).symm
      rw [hpart, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
      exact Q.col_sum x⟩
  let P : FiniteChannel X := FiniteChannel.ofMatrix M_P hM_P
  have hQP : BlackwellEquiv Q P :=
    blackwellEquiv_of_rowGather Q P v idxQ αQ hαQ_nn hQ_row fun j ↦ (hQ_gather j).symm
  rw [mem_maxLDPChannels_iff, isMaximalIn_iff]
  refine ⟨mem_epsLDPChannels_iff.mpr hQ_ldp, fun B hB hQB ↦ ?_⟩
  have hB_ldp : ∀ yt : B.Out, B.matrix yt ∈ ldpCone X ε :=
    (isEpsLDP_iff_rows_mem_ldpCone B).mp (mem_epsLDPChannels_iff.mp hB)
  obtain ⟨W, hW, hW_eq⟩ := blackwellDom_iff.mp hQB
  have hW_ray : ∀ (y : Q.Out) (yt : B.Out), 0 < W y yt → B.matrix yt ≠ 0 →
      Q.matrix y ≠ 0 ∧ (ℝ ∙₊ B.matrix yt).IsFaceOf (ldpCone X ε) ∧
        (ℝ ∙₊ B.matrix yt) = (ℝ ∙₊ Q.matrix y) := by
    intro y yt hWpos hByt
    have hQy_ne : Q.matrix y ≠ 0 := hW_eq ▸ row_ne_zero_of_pos_weight hW B.nonneg hWpos hByt
    have hQy_ext := hQ_ext y hQy_ne
    have hsum_mem : ∑ yt' : B.Out, W y yt' • B.matrix yt' ∈ (ℝ ∙₊ Q.matrix y) := by
      rw [← mul_row_eq_sum_smul W B.matrix y, ← hW_eq]
      exact PointedCone.subset_hull (Set.mem_singleton _)
    have hByt_mem : B.matrix yt ∈ (ℝ ∙₊ Q.matrix y) :=
      hQy_ext.mem_of_sum_smul_mem hB_ldp (fun yt' ↦ hW.nonneg y yt') hsum_mem yt hWpos
    obtain ⟨r, hr_pos, hr_eq⟩ := exists_pos_smul_of_mem_ray hByt hByt_mem
    have hface : (ℝ ∙₊ B.matrix yt).IsFaceOf (ldpCone X ε) :=
      ((hr_eq ▸ (extremalRayGen_smul_iff hr_pos).mpr ⟨hQy_ne, hQy_ext⟩)).2
    exact ⟨hQy_ne, hface, hr_eq ▸ ray_smul_eq_ray hr_pos _⟩
  have hB_ext : ∀ yt : B.Out, B.matrix yt ≠ 0 → (ℝ ∙₊ B.matrix yt).IsFaceOf (ldpCone X ε) :=
    fun yt hByt ↦ let ⟨y, hy⟩ := exists_pos_weight_of_col_sum hW yt; (hW_ray y yt hy hByt).2.1
  have hgather_eq : ∀ j : J, gatherRow B j = gatherRow Q j := fun j ↦ by
    ext x
    dsimp only [gatherRow]
    conv_rhs => enter [2, y]; rw [hW_eq, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun yt _ ↦ ?_
    split_ifs with hcond
    · have hsum1 : ∑ y ∈ Finset.univ.filter
          (fun y : Q.Out ↦ Q.matrix y ≠ 0 ∧ (ℝ ∙₊ Q.matrix y) = j.1), W y yt =
          ∑ y : Q.Out, W y yt :=
        Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy_not ↦ by
          by_contra hW_ne
          have hW_pos : 0 < W y yt := lt_of_le_of_ne (hW.nonneg y yt) (Ne.symm hW_ne)
          obtain ⟨hQy_ne, _, hray_eq⟩ := hW_ray y yt hW_pos hcond.1
          exact hy_not
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hQy_ne, hray_eq.symm.trans hcond.2⟩)
      rw [hsum1, hW.col_sum yt, one_mul]
    · by_cases hByt0 : B.matrix yt = 0
      · rw [congrFun hByt0 x, Pi.zero_apply, mul_zero]
      · have hray : (ℝ ∙₊ B.matrix yt) ≠ j.1 := fun hr ↦ hcond ⟨hByt0, hr⟩
        have hsum0 : ∑ y ∈ Finset.univ.filter
            (fun y : Q.Out ↦ Q.matrix y ≠ 0 ∧ (ℝ ∙₊ Q.matrix y) = j.1), W y yt = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by
            obtain ⟨_, _, hQray⟩ := Finset.mem_filter.mp hy
            by_contra hW_ne
            have hW_pos : 0 < W y yt := lt_of_le_of_ne (hW.nonneg y yt) (Ne.symm hW_ne)
            exact hray ((hW_ray y yt hW_pos hByt0).2.2.trans hQray)
        rw [hsum0, zero_mul]
  obtain ⟨idxB, αB, hαB_nn, hB_row, hB_gather⟩ := hex_decomp B hB_ext
  have hBP : BlackwellEquiv B P :=
    blackwellEquiv_of_rowGather B P v idxB αB hαB_nn hB_row
      fun j ↦ ((hB_gather j).trans (hgather_eq j)).symm
  exact (blackwellEquiv_iff.mp (hBP.trans hQP.symm)).1

private lemma exists_extremalRow_channel_blackwellDom {X : Type u} [Finite X]
    {ε : ℝ} (hε : 0 ≤ ε) {Q : FiniteChannel X} (hQ : Q ∈ epsLDPChannels X ε) :
    ∃ Qtilde : FiniteChannel X, Qtilde.IsEpsLDP ε ∧
      (∀ z : Qtilde.Out, Qtilde.matrix z ≠ 0 →
        (ℝ ∙₊ Qtilde.matrix z).IsFaceOf (ldpCone X ε)) ∧
      BlackwellDom Q Qtilde := by
  classical
  cases nonempty_fintype X
  have hC_eq := ldpCone_eq_ofMatrix_full (X := X) hε
  have hsal_mat :
      ((PointedCone.comap (ldpFullConstraintMatrix X ε).mulVecLin
        (PointedCone.positive ℝ ((ldpConstraintIdx X ⊕ X) → ℝ)) :
          PointedCone ℝ (X → ℝ)) : ConvexCone ℝ (X → ℝ)).Salient :=
    hC_eq ▸ salient_ldpCone ε
  obtain ⟨s, hs_ext, hs_hull⟩ := (polyhedralCone_caratheodory hsal_mat).2
  have hs_ext' : ∀ v ∈ s, v ≠ 0 ∧ (ℝ ∙₊ v).IsFaceOf (ldpCone X ε) :=
    fun v hv ↦ hC_eq.symm ▸ hs_ext v hv
  have hs_mem : ∀ v ∈ s, v ∈ ldpCone X ε := fun v hv ↦
    (hs_ext' v hv).2.le (PointedCone.subset_hull (Set.mem_singleton v))
  have hQ_rows : ∀ y : Q.Out, Q.matrix y ∈ PointedCone.hull ℝ (s : Set (X → ℝ)) := fun y ↦
    (hC_eq.trans hs_hull) ▸ (isEpsLDP_iff_rows_mem_ldpCone Q).mp (mem_epsLDPChannels_iff.mp hQ) y
  have hdecomp : ∀ y : Q.Out, ∃ c : (X → ℝ) → ℝ, (∀ v, 0 ≤ c v) ∧
      Q.matrix y = ∑ v ∈ s, c v • v := fun y ↦ by
    obtain ⟨f, hsupp, hf_nn, hf_sum⟩ := PointedCone.mem_hull_set.mp (hQ_rows y)
    refine ⟨f, hf_nn, hf_sum ▸ ?_⟩
    change (∑ v ∈ f.support, f v • v) = ∑ v ∈ s, f v • v
    exact Finset.sum_subset (Finset.coe_subset.mp hsupp) fun v _ hv ↦ by
      rw [Finsupp.notMem_support_iff.mp hv, zero_smul]
  choose c hc_nn hc_eq using hdecomp
  let Qtilde : FiniteChannel X :=
    { Out := Q.Out × s
      matrix := Matrix.of fun p x ↦ c p.1 p.2.1 * p.2.1 x
      nonneg := fun p x ↦
        mul_nonneg (hc_nn p.1 p.2.1) ((mem_ldpCone_iff.mp (hs_mem p.2.1 p.2.2)).1 x)
      col_sum := fun x ↦ by
        simp only [Matrix.of_apply, Fintype.sum_prod_type, Finset.univ_eq_attach]
        have hrow : ∀ y : Q.Out, ∑ v ∈ s.attach, c y v.1 * v.1 x = Q.matrix y x := fun y ↦ by
          rw [Finset.sum_attach s (fun v ↦ c y v * v x)]
          simpa [Finset.sum_apply] using (congrFun (hc_eq y) x).symm
        simp_rw [hrow]; exact Q.col_sum x }
  refine ⟨Qtilde, (isEpsLDP_iff_rows_mem_ldpCone Qtilde).mpr fun p ↦
      (ldpCone X ε).smul_mem (hc_nn p.1 p.2.1) (hs_mem p.2.1 p.2.2), fun p hp_ne ↦ ?_, ?_⟩
  · change (ℝ ∙₊ (c p.1 p.2.1 • p.2.1)).IsFaceOf (ldpCone X ε)
    have hc_pos : 0 < c p.1 p.2.1 := lt_of_le_of_ne (hc_nn p.1 p.2.1) fun hc0 ↦
      hp_ne (by ext x; simp [Qtilde, ← hc0])
    exact ((extremalRayGen_smul_iff hc_pos).mpr (hs_ext' p.2.1 p.2.2)).2
  · refine blackwellDom_iff.mpr ⟨Matrix.of fun y' p ↦ if p.1 = y' then 1 else 0,
      isChannelMatrix_iff.mpr
        ⟨fun _ _ ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num, fun _ ↦ by simp⟩, ?_⟩
    ext y' x
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_eq_single y' fun y hy ↦ by simp [hy]]
    dsimp [Qtilde]
    simp only [↓reduceIte, one_mul]
    rw [Finset.sum_attach s (fun v ↦ c y' v * v x)]
    simpa [Finset.sum_apply] using congrFun (hc_eq y') x

/-- Every $\varepsilon$-LDP channel $Q \in \mathcal{Q}_{X, \varepsilon}$ ($\varepsilon \ge 0$, $X$
nonempty) is Blackwell-dominated by a maximal $\varepsilon$-LDP channel
$\tilde{Q} \in \max(\mathcal{Q}_{X, \varepsilon})$. -/
theorem exists_maxLDPChannels_blackwellDom {X : Type u} [Finite X] [Nonempty X] {ε : ℝ}
    (hε : 0 ≤ ε) {Q : FiniteChannel X} (hQ : Q ∈ epsLDPChannels X ε) :
    ∃ Qtilde ∈ maxLDPChannels X ε, BlackwellDom Q Qtilde := by
  obtain ⟨Qtilde, hQt_ldp, hQt_ext, hdom⟩ := exists_extremalRow_channel_blackwellDom hε hQ
  exact ⟨Qtilde, mem_maxLDPChannels_of_rows_isExtremalRayGen hε hQt_ldp hQt_ext, hdom⟩

/-- **Proposition 8** (`\label{prop:max_LDP_geo}`): for $\varepsilon \ge 0$ and nonempty finite
$X$, a channel $Q$ belongs to `maxLDPChannels X ε` if and only if $Q$ is $\varepsilon$-LDP and every
nonzero row of $Q$ is an extremal ray generator of `ldpCone X ε`. -/
theorem mem_maxLDPChannels_iff_isExtremalRayGen {X : Type u} [Finite X] [Nonempty X] {ε : ℝ}
    (hε : 0 ≤ ε) (Q : FiniteChannel X) :
    Q ∈ maxLDPChannels X ε ↔
      Q.IsEpsLDP ε ∧ ∀ y : Q.Out, Q.matrix y ≠ 0 → (ℝ ∙₊ Q.matrix y).IsFaceOf (ldpCone X ε) := by
  refine ⟨fun hmax ↦ ?_, fun ⟨hldp, hext⟩ ↦
    mem_maxLDPChannels_of_rows_isExtremalRayGen hε hldp hext⟩
  obtain ⟨hQ_mem, hQ_max⟩ := isMaximalIn_iff.mp (mem_maxLDPChannels_iff.mp hmax)
  have hQ_ldp : Q.IsEpsLDP ε := mem_epsLDPChannels_iff.mp hQ_mem
  refine ⟨hQ_ldp, fun y hy_ne ↦ ?_⟩
  obtain ⟨Qtilde, hQt_ldp, hQt_ext, hdom⟩ := exists_extremalRow_channel_blackwellDom hε hQ_mem
  obtain ⟨W, hW, hW_eq⟩ :=
    blackwellDom_iff.mp (hQ_max Qtilde (mem_epsLDPChannels_iff.mpr hQt_ldp) hdom)
  obtain ⟨z, hWzy⟩ := exists_pos_weight_of_col_sum hW y
  have hQt_z_ne : Qtilde.matrix z ≠ 0 :=
    hW_eq ▸ row_ne_zero_of_pos_weight hW Q.nonneg hWzy hy_ne
  have hQt_z_ext := hQt_ext z hQt_z_ne
  have hsum_mem : ∑ y' : Q.Out, W z y' • Q.matrix y' ∈ (ℝ ∙₊ Qtilde.matrix z) := by
    rw [← mul_row_eq_sum_smul W Q.matrix z, ← hW_eq]
    exact PointedCone.subset_hull (Set.mem_singleton _)
  have hy_mem : Q.matrix y ∈ (ℝ ∙₊ Qtilde.matrix z) :=
    hQt_z_ext.mem_of_sum_smul_mem ((isEpsLDP_iff_rows_mem_ldpCone Q).mp hQ_ldp)
      (fun y' ↦ hW.nonneg z y') hsum_mem y hWzy
  obtain ⟨r, hr_pos, hr_eq⟩ := exists_pos_smul_of_mem_ray hy_ne hy_mem
  exact ((hr_eq ▸ (extremalRayGen_smul_iff hr_pos).mpr ⟨hQt_z_ne, hQt_z_ext⟩)).2

/-- **Proposition 8** (`\label{prop:max_LDP_geo}`, restricted to $\mathcal{Q}_{X, \varepsilon}$):
for $Q \in \mathcal{Q}_{X, \varepsilon}$, $Q \in \max(\mathcal{Q}_{X, \varepsilon})$ if and only if
every nonzero row of $Q$ is an extremal ray generator of `ldpCone X ε`. -/
theorem mem_maxLDPChannels_iff_of_isEpsLDP {X : Type u} [Finite X] [Nonempty X] {ε : ℝ}
    (hε : 0 ≤ ε) {Q : FiniteChannel X} (hQ : Q ∈ epsLDPChannels X ε) :
    Q ∈ maxLDPChannels X ε ↔
      ∀ y : Q.Out, Q.matrix y ≠ 0 → (ℝ ∙₊ Q.matrix y).IsFaceOf (ldpCone X ε) := by
  rw [mem_maxLDPChannels_iff_isExtremalRayGen hε, and_iff_right (mem_epsLDPChannels_iff.mp hQ)]

/-! ### 5. Staircase matrix, extreme rays, maximal LDP polytope, and Theorem 5 -/

/-- Nonempty proper subsets $\mathcal{B}(X) = 2^X \setminus \{\emptyset, X\}$ of a finite alphabet
$X$. -/
abbrev ProperSubset (X : Type u) [Fintype X] : Type u :=
  {Z : Finset X // Z.Nonempty ∧ Z ≠ Finset.univ}

/-- Scoped computable `Fintype` instance on `ProperSubset X`, deciding $Z \ne X$ via
`#Z ≠ Fintype.card X` (`Finset.card_eq_iff_eq_univ`) without requiring `[DecidableEq X]`. -/
scoped instance instFintypeProperSubset (X : Type u) [Fintype X] : Fintype (ProperSubset X) :=
  let _ : DecidablePred (fun Z : Finset X ↦ Z.Nonempty ∧ Z ≠ Finset.univ) := fun Z ↦
    decidable_of_iff (Z.Nonempty ∧ Z.card ≠ Fintype.card X)
      (and_congr_right' (not_congr (Finset.card_eq_iff_eq_univ Z)))
  Subtype.fintype _

/-- When $X$ has at least two distinct elements, `ProperSubset X` is nonempty. -/
theorem ProperSubset.nonempty {X : Type u} [Fintype X] [Nontrivial X] :
    Nonempty (ProperSubset X) := by
  classical
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  exact ⟨⟨{x₁}, Finset.singleton_nonempty x₁, fun huniv ↦
    hne (Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ x₂)).symm⟩⟩

private lemma ProperSubset.exists_notMem {X : Type u} [Fintype X] (Z : ProperSubset X) :
    ∃ x : X, x ∉ Z.1 := by
  by_contra hall; push Not at hall; exact Z.2.2 (Finset.eq_univ_iff_forall.mpr hall)

/-- **Definition 11 (Eq. `\label{eq:staircase_mat}`)**: staircase matrix
$S_{X, \varepsilon} \in \{1, e^\varepsilon\}^{\mathcal{B}(X) \times X}$ with
$(S_{X, \varepsilon})_{y, x} = e^\varepsilon$ if $x \in y$ and $1$ otherwise. -/
noncomputable def staircaseMatrix (X : Type u) [Fintype X] (ε : ℝ) :
    Matrix (ProperSubset X) X ℝ :=
  Matrix.of fun y x ↦
    let _ := Classical.decPred (· ∈ y.1)
    if x ∈ y.1 then Real.exp ε else 1

@[simp, grind =] theorem staircaseMatrix_of_mem {X : Type u} [Fintype X] (ε : ℝ)
    {y : ProperSubset X} {x : X} (hx : x ∈ y.1) : staircaseMatrix X ε y x = Real.exp ε := by
  simp [staircaseMatrix, hx]

@[simp, grind =] theorem staircaseMatrix_of_notMem {X : Type u} [Fintype X] (ε : ℝ)
    {y : ProperSubset X} {x : X} (hx : x ∉ y.1) : staircaseMatrix X ε y x = 1 := by
  simp [staircaseMatrix, hx]

private lemma staircaseMatrix_one_le {X : Type u} [Fintype X] {ε : ℝ} (hε : 0 ≤ ε)
    (y : ProperSubset X) (x : X) : 1 ≤ staircaseMatrix X ε y x := by
  by_cases hx : x ∈ y.1
  · rw [staircaseMatrix_of_mem ε hx]; exact Real.one_le_exp hε
  · rw [staircaseMatrix_of_notMem ε hx]

private lemma staircaseMatrix_pos {X : Type u} [Fintype X] (ε : ℝ) (y : ProperSubset X) (x : X) :
    0 < staircaseMatrix X ε y x := by
  by_cases hx : x ∈ y.1
  · rw [staircaseMatrix_of_mem ε hx]; exact Real.exp_pos ε
  · rw [staircaseMatrix_of_notMem ε hx]; exact one_pos

private lemma staircaseMatrix_mem_ldpCone {X : Type u} [Fintype X] {ε : ℝ} (hε : 0 ≤ ε)
    (y : ProperSubset X) : staircaseMatrix X ε y ∈ ldpCone X ε := by
  have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [mem_ldpCone_iff]
  refine ⟨fun x ↦ (staircaseMatrix_pos ε y x).le, fun x x' ↦ ?_⟩
  by_cases hx : x ∈ y.1 <;> by_cases hx' : x' ∈ y.1 <;>
    simp only [staircaseMatrix_of_mem, staircaseMatrix_of_notMem, hx, hx', not_false_eq_true] <;>
    nlinarith

/-- **Lemma 10** (`\label{lem:ext_ray_LDP}`): for $\varepsilon > 0$ on a nontrivial finite alphabet
$X$, a vector $v$ is an extremal ray generator of `ldpCone X ε` if and only if
$v = c (S_{X, \varepsilon})_{Z, *}$ for some nonempty proper subset $Z \in \mathcal{B}(X)$ and
constant $c > 0$. -/
theorem isExtremalRayGen_ldpCone_iff {X : Type u} [Fintype X] [Nontrivial X] {ε : ℝ}
    (hε : 0 < ε) {v : X → ℝ} :
    (v ≠ 0 ∧ (ℝ ∙₊ v).IsFaceOf (ldpCone X ε)) ↔
      ∃ (Z : ProperSubset X) (c : ℝ), 0 < c ∧ v = c • staircaseMatrix X ε Z := by
  classical
  have hCone := ldpCone_eq_ofMatrix_diff (X := X) hε
  have hsal :
      ((PointedCone.comap (ldpDiffMatrix X ε).mulVecLin
        (PointedCone.positive ℝ (ldpConstraintIdx X → ℝ)) :
          PointedCone ℝ (X → ℝ)) : ConvexCone ℝ (X → ℝ)).Salient :=
    hCone ▸ salient_ldpCone ε
  let Kact : (X → ℝ) → Submodule ℝ (X → ℝ) := fun w ↦
    LinearMap.ker ((ldpDiffMatrix X ε).submatrix
      (Subtype.val : {p : ldpConstraintIdx X | (ldpDiffMatrix X ε *ᵥ w) p = 0} →
        ldpConstraintIdx X) id).mulVecLin
  have hKact_iff : ∀ w u : X → ℝ,
      u ∈ Kact w ↔ ∀ p : ldpConstraintIdx X,
        (ldpDiffMatrix X ε *ᵥ w) p = 0 → (ldpDiffMatrix X ε *ᵥ u) p = 0 := fun w u ↦ by
    refine ⟨fun hu p hp ↦ ?_, fun hu ↦ LinearMap.mem_ker.mpr (funext fun ⟨p, hp⟩ ↦ ?_)⟩
    · have h0 := congrFun (LinearMap.mem_ker.mp hu) ⟨p, hp⟩
      exact h0
    · exact hu p hp
  refine ⟨fun hv_ext ↦ ?_, ?_⟩
  · have hv_mem : v ∈ ldpCone X ε := hv_ext.2.le (PointedCone.subset_hull (Set.mem_singleton v))
    have hv_ne : v ≠ 0 := hv_ext.1
    have hv_pos : ∀ x : X, 0 < v x := pos_of_mem_ldpCone_of_ne_zero hv_mem hv_ne
    have hker : Kact v = (ℝ ∙ v) :=
      (isExtremalRayGen_ofMatrix_iff_ker_activeSubmatrix hsal
        (hCone ▸ hv_mem) hv_ne).mp (hCone ▸ hv_ext)
    let a : ℝ := Finset.univ.inf' Finset.univ_nonempty v
    let b : ℝ := Finset.univ.sup' Finset.univ_nonempty v
    obtain ⟨x_min, _, hxmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
    obtain ⟨x_max, _, hxmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
    have hxmin' : v x_min = a := hxmin.symm
    have hxmax' : v x_max = b := hxmax.symm
    have ha_le : ∀ x : X, a ≤ v x := fun x ↦ Finset.inf'_le v (Finset.mem_univ x)
    have hb_ge : ∀ x : X, v x ≤ b := fun x ↦ Finset.le_sup' v (Finset.mem_univ x)
    have ha_pos : 0 < a := by rw [← hxmin']; exact hv_pos x_min
    have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
    have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
    have hb_le_ea : b ≤ Real.exp ε * a := by
      have hdiff := (mem_ldpCone_iff.mp hv_mem).2 x_min x_max
      rw [hxmin', hxmax'] at hdiff; linarith
    have hb_eq_ea : b = Real.exp ε * a := by
      by_contra hne
      have hlt : b < Real.exp ε * a := lt_of_le_of_ne hb_le_ea hne
      obtain ⟨x₁, x₂, hx₁₂⟩ := exists_pair_ne X
      have hker_e : Pi.single x₁ (1 : ℝ) ∈ Kact v := (hKact_iff v _).mpr fun p hp ↦ by
        rw [ldpDiffMatrix_mulVec_apply] at hp
        nlinarith [ha_le p.1.1, hb_ge p.1.2]
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hker ▸ hker_e)
      have hr2 := congrFun hr x₂; have hr1 := congrFun hr x₁
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hx₁₂.symm,
        Pi.single_eq_same] at hr1 hr2
      simp [(mul_eq_zero.mp hr2).resolve_right (hv_pos x₂).ne'] at hr1
    have ha_lt_b : a < b := by nlinarith
    have hv_two : ∀ x : X, v x = a ∨ v x = b := fun x₀ ↦ by
      by_contra hnot; push Not at hnot; rcases hnot with ⟨hx₀a, hx₀b⟩
      have hker_e : Pi.single x₀ (1 : ℝ) ∈ Kact v := (hKact_iff v _).mpr fun p hp ↦ by
        rw [ldpDiffMatrix_mulVec_apply] at hp
        have hvp1 : v p.1.1 = a := by nlinarith [ha_le p.1.1, hb_ge p.1.2]
        have hvp2 : v p.1.2 = b := by nlinarith [ha_le p.1.1, hb_ge p.1.2]
        have hx₀_p1 : p.1.1 ≠ x₀ := fun h ↦ hx₀a (by rw [← h]; exact hvp1)
        have hx₀_p2 : p.1.2 ≠ x₀ := fun h ↦ hx₀b (by rw [← h]; exact hvp2)
        rw [ldpDiffMatrix_mulVec_apply, Pi.single_eq_of_ne hx₀_p1, Pi.single_eq_of_ne hx₀_p2]
        ring
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hker ▸ hker_e)
      have hne_min : x_min ≠ x₀ := fun h ↦ hx₀a (by rw [← h]; exact hxmin')
      have hr_min := congrFun hr x_min; have hr_0 := congrFun hr x₀
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne_min,
        Pi.single_eq_same] at hr_min hr_0
      simp [(mul_eq_zero.mp hr_min).resolve_right (hv_pos x_min).ne'] at hr_0
    let Zset : Finset X := Finset.univ.filter (fun x ↦ v x = b)
    have hZ_proper : Zset ≠ Finset.univ := fun huniv ↦ by
      have hmem : x_min ∈ Zset := by rw [huniv]; exact Finset.mem_univ x_min
      have hvb : v x_min = b := (Finset.mem_filter.mp hmem).2
      linarith
    let Z : ProperSubset X :=
      ⟨Zset, ⟨x_max, Finset.mem_filter.mpr ⟨Finset.mem_univ x_max, hxmax'⟩⟩, hZ_proper⟩
    refine ⟨Z, a, ha_pos, funext fun x ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ Z.1
    · rw [staircaseMatrix_of_mem ε hx]; linarith [(Finset.mem_filter.mp hx).2]
    · rw [staircaseMatrix_of_notMem ε hx, mul_one]
      exact (hv_two x).resolve_right fun hvb ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hvb⟩)
  · rintro ⟨Z, c, hc_pos, rfl⟩
    rw [extremalRayGen_smul_iff hc_pos, hCone]
    let w : X → ℝ := staircaseMatrix X ε Z
    have hw_mem :
        w ∈ PointedCone.comap (ldpDiffMatrix X ε).mulVecLin
          (PointedCone.positive ℝ (ldpConstraintIdx X → ℝ)) :=
      hCone ▸ staircaseMatrix_mem_ldpCone hε.le Z
    obtain ⟨z'₀, hz'₀⟩ := Z.2.1
    obtain ⟨z₀, hz₀⟩ := Z.exists_notMem
    have hw_ne : w ≠ 0 := fun h0 ↦ (staircaseMatrix_pos ε Z z'₀).ne' (congrFun h0 z'₀)
    rw [isExtremalRayGen_ofMatrix_iff_ker_activeSubmatrix hsal hw_mem hw_ne]
    refine le_antisymm (fun u hu ↦ ?_)
      (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr <| (hKact_iff w w).mpr fun _ hp ↦ hp)
    have hact : ∀ z z' : X, z ∉ Z.1 → z' ∈ Z.1 → u z' = Real.exp ε * u z := fun z z' hz hz' ↦ by
      have hne : z ≠ z' := fun h ↦ hz (h ▸ hz')
      have hp_act : (ldpDiffMatrix X ε *ᵥ w) ⟨(z, z'), hne⟩ = 0 := by
        rw [ldpDiffMatrix_mulVec_apply]
        dsimp [w]; rw [staircaseMatrix_of_notMem ε hz, staircaseMatrix_of_mem ε hz']; ring
      have hu_p := (hKact_iff w u).mp hu ⟨(z, z'), hne⟩ hp_act
      rw [ldpDiffMatrix_mulVec_apply] at hu_p; linarith
    refine Submodule.mem_span_singleton.mpr ⟨u z₀, funext fun x ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, w]
    by_cases hx : x ∈ Z.1
    · rw [staircaseMatrix_of_mem ε hx, mul_comm]; exact (hact z₀ x hz₀ hx).symm
    · rw [staircaseMatrix_of_notMem ε hx, mul_one]
      exact mul_left_cancel₀ (Real.exp_pos ε).ne'
        ((hact z₀ z'₀ hz₀ hz'₀).symm.trans (hact x z'₀ hx hz'₀))

/-- Distinct rows of `staircaseMatrix X ε` ($\varepsilon > 0$) generate distinct extreme rays: if
$c_1 (S_{X, \varepsilon})_{Z_1, *} = c_2 (S_{X, \varepsilon})_{Z_2, *}$ with $c_1, c_2 > 0$, then
$Z_1 = Z_2$ and $c_1 = c_2$. -/
theorem eq_and_eq_of_smul_staircaseMatrix_eq {X : Type u} [Fintype X] {ε : ℝ} (hε : 0 < ε)
    {Z₁ Z₂ : ProperSubset X} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : c₁ • staircaseMatrix X ε Z₁ = c₂ • staircaseMatrix X ε Z₂) :
    Z₁ = Z₂ ∧ c₁ = c₂ := by
  obtain ⟨x₁, hx₁⟩ := Z₁.exists_notMem
  obtain ⟨x₂, hx₂⟩ := Z₂.exists_notMem
  have hc₂_le_c₁ : c₂ ≤ c₁ := by
    have hval := congrFun h x₁
    simp only [Pi.smul_apply, smul_eq_mul, staircaseMatrix_of_notMem ε hx₁, mul_one] at hval
    nlinarith [staircaseMatrix_one_le hε.le Z₂ x₁]
  have hc₁_le_c₂ : c₁ ≤ c₂ := by
    have hval := congrFun h x₂
    simp only [Pi.smul_apply, smul_eq_mul, staircaseMatrix_of_notMem ε hx₂, mul_one] at hval
    nlinarith [staircaseMatrix_one_le hε.le Z₁ x₂]
  have hc_eq : c₁ = c₂ := le_antisymm hc₁_le_c₂ hc₂_le_c₁
  refine ⟨Subtype.ext (Finset.ext fun x ↦ ?_), hc_eq⟩
  have hval := congrFun h x
  simp only [Pi.smul_apply, smul_eq_mul, hc_eq] at hval
  have hS : staircaseMatrix X ε Z₁ x = staircaseMatrix X ε Z₂ x := mul_left_cancel₀ hc₂.ne' hval
  have hexp_ne : Real.exp ε ≠ 1 := (Real.one_lt_exp_iff.mpr hε).ne'
  by_cases hm₁ : x ∈ Z₁.1 <;> by_cases hm₂ : x ∈ Z₂.1
  · simp [hm₁, hm₂]
  · rw [staircaseMatrix_of_mem ε hm₁, staircaseMatrix_of_notMem ε hm₂] at hS
    exact absurd hS hexp_ne
  · rw [staircaseMatrix_of_notMem ε hm₁, staircaseMatrix_of_mem ε hm₂] at hS
    exact absurd hS.symm hexp_ne
  · simp [hm₁, hm₂]

/-- **Definition 11 (Eq. `\label{eq:stot_const_staircase}`)**: maximal $\varepsilon$-LDP polytope
$\mathcal{S}_{X, \varepsilon} = \{c \in \mathbb{R}_+^{\mathcal{B}(X)} \mid
c^\top S_{X, \varepsilon} = \mathbf{1}_X^\top\}$. -/
def maxLDPPolytopeSet (X : Type u) [Fintype X] (ε : ℝ) : Set (ProperSubset X → ℝ) :=
  {c | (∀ y, 0 ≤ c y) ∧ c ᵥ* staircaseMatrix X ε = 1}

/-- Definitional unfolding of `maxLDPPolytopeSet`. -/
theorem maxLDPPolytopeSet_def (X : Type u) [Fintype X] (ε : ℝ) :
    maxLDPPolytopeSet X ε = {c | (∀ y, 0 ≤ c y) ∧ c ᵥ* staircaseMatrix X ε = 1} := by rfl

@[simp, grind =] theorem mem_maxLDPPolytopeSet_iff {X : Type u} [Fintype X] {ε : ℝ}
    {c : ProperSubset X → ℝ} :
    c ∈ maxLDPPolytopeSet X ε ↔ (∀ y, 0 ≤ c y) ∧ c ᵥ* staircaseMatrix X ε = 1 := by rfl

/-- Subtype carrier $\mathcal{S}_{X, \varepsilon}$ of the maximal $\varepsilon$-LDP polytope. -/
abbrev MaxLDPPolytope (X : Type u) [Fintype X] (ε : ℝ) : Type u := maxLDPPolytopeSet X ε

/-- `maxLDPPolytopeSet X ε` is convex over $\mathbb{R}$. -/
theorem convex_maxLDPPolytopeSet (X : Type u) [Fintype X] (ε : ℝ) :
    Convex ℝ (maxLDPPolytopeSet X ε) := fun _ hc₁ _ hc₂ a b ha hb hab ↦ by
  rw [mem_maxLDPPolytopeSet_iff] at hc₁ hc₂ ⊢
  refine ⟨fun y ↦ add_nonneg (mul_nonneg ha (hc₁.1 y)) (mul_nonneg hb (hc₂.1 y)), ?_⟩
  rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, hc₁.2, hc₂.2, ← add_smul, hab,
    one_smul]

private lemma continuous_sum_mul_const {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- For $\varepsilon \ge 0$, `maxLDPPolytopeSet X ε` is compact in $\mathbb{R}^{\mathcal{B}(X)}$. -/
theorem isCompact_maxLDPPolytopeSet {X : Type u} [Fintype X] {ε : ℝ} (hε : 0 ≤ ε) :
    IsCompact (maxLDPPolytopeSet X ε) := by
  have hsub : maxLDPPolytopeSet X ε ⊆
      Set.pi Set.univ (fun _ : ProperSubset X ↦ Set.Icc (0 : ℝ) 1) := by
    intro c hc y _
    obtain ⟨hc_nn, hc_sum⟩ := mem_maxLDPPolytopeSet_iff.mp hc
    obtain ⟨x₀, hx₀⟩ := y.2.1
    have hcol : ∑ y' : ProperSubset X, c y' * staircaseMatrix X ε y' x₀ = 1 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hc_sum x₀
    have hle : c y * staircaseMatrix X ε y x₀ ≤ 1 := by
      rw [← hcol]
      exact Finset.single_le_sum
        (fun y' _ ↦ mul_nonneg (hc_nn y') (staircaseMatrix_pos ε y' x₀).le) (Finset.mem_univ y)
    rw [staircaseMatrix_of_mem ε hx₀] at hle
    exact ⟨hc_nn y, by nlinarith [Real.one_le_exp hε, hc_nn y]⟩
  have hclosed : IsClosed (maxLDPPolytopeSet X ε) := by
    have hEq : maxLDPPolytopeSet X ε =
        (⋂ y : ProperSubset X, {c : ProperSubset X → ℝ | 0 ≤ c y}) ∩
          {c : ProperSubset X → ℝ | c ᵥ* staircaseMatrix X ε = 1} := by
      ext c; simp [maxLDPPolytopeSet]
    rw [hEq]
    refine IsClosed.inter
      (isClosed_iInter fun y ↦ isClosed_le continuous_const (continuous_apply y))
      (isClosed_eq (continuous_pi fun x ↦ ?_) continuous_const)
    simpa [Matrix.vecMul, dotProduct] using
      continuous_sum_mul_const Finset.univ (fun y (c : ProperSubset X → ℝ) ↦
        c y * staircaseMatrix X ε y x) fun y _ ↦ (continuous_apply y).mul continuous_const
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- On a nontrivial finite alphabet $X$ with $\varepsilon \ge 0$, `maxLDPPolytopeSet X ε` is
nonempty (witnessed by uniform weights on singleton subsets). -/
theorem maxLDPPolytopeSet_nonempty {X : Type u} [Fintype X] [Nontrivial X] {ε : ℝ} (hε : 0 ≤ ε) :
    (maxLDPPolytopeSet X ε).Nonempty := by
  classical
  have hcard_gt : 1 < Fintype.card X := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  let singleProper : X → ProperSubset X := fun z ↦
    ⟨{z}, Finset.singleton_nonempty z, fun huniv ↦ by
      have hc := congrArg Finset.card huniv
      simp only [Finset.card_singleton, Finset.card_univ] at hc; omega⟩
  have hsingle_inj : Function.Injective singleProper := fun _ _ h ↦
    Finset.singleton_injective (congrArg Subtype.val h)
  let denom : ℝ := Real.exp ε + ((Fintype.card X : ℝ) - 1)
  have hm_ge : (2 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast hcard_gt
  have hdenom_pos : 0 < denom := by dsimp [denom]; linarith [Real.one_le_exp hε]
  let c : ProperSubset X → ℝ := fun y ↦
    if y ∈ Finset.univ.image singleProper then 1 / denom else 0
  refine ⟨c, mem_maxLDPPolytopeSet_iff.mpr ⟨fun y ↦ ?_, ?_⟩⟩
  · dsimp [c]; split_ifs <;> [exact div_nonneg zero_le_one hdenom_pos.le; exact le_rfl]
  · ext x
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, c, ite_mul, zero_mul, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun y ↦ y ∈ Finset.univ.image singleProper) =
        Finset.univ.image singleProper := by ext y; simp
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ hsingle_inj h),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      staircaseMatrix_of_mem ε (Finset.mem_singleton_self x)]
    have herase : ∑ z ∈ (Finset.univ : Finset X).erase x,
        (1 / denom) * staircaseMatrix X ε (singleProper z) x =
        (1 / denom) * ((Fintype.card X : ℝ) - 1) := by
      have hterm : ∀ z ∈ (Finset.univ : Finset X).erase x,
          (1 / denom) * staircaseMatrix X ε (singleProper z) x = 1 / denom := fun z hz ↦ by
        have hxz : x ≠ z := (Finset.mem_erase.mp hz).1.symm
        rw [staircaseMatrix_of_notMem ε (Finset.notMem_singleton.mpr hxz), mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_one, mul_comm]
    rw [herase, ← mul_add, one_div_mul_cancel hdenom_pos.ne']

/-- When $X$ is nontrivial and $\varepsilon \ge 0$, `MaxLDPPolytope X ε` is nonempty. -/
theorem MaxLDPPolytope.nonempty {X : Type u} [Fintype X] [Nontrivial X] {ε : ℝ} (hε : 0 ≤ ε) :
    Nonempty (MaxLDPPolytope X ε) :=
  (maxLDPPolytopeSet_nonempty hε).to_subtype

/-- **Definition 11 (Eq. `\label{eq:extremal_LDP_ch}`)**: extremal $\varepsilon$-LDP channel
$Q_{\mathrm{ex}}^{(c)} = \bigoplus_{y \in \mathcal{B}(X)} c_y (S_{X, \varepsilon})_{y, *}$ with
weight vector $c \in \mathcal{S}_{X, \varepsilon}$. -/
@[expose] noncomputable def extremalLDPChannel {X : Type u} [Fintype X] {ε : ℝ} (hε : 0 ≤ ε)
    (c : MaxLDPPolytope X ε) : FiniteChannel X where
  Out := ProperSubset X
  matrix := Matrix.of fun y x ↦ c.1 y * staircaseMatrix X ε y x
  nonneg y x := by
    refine mul_nonneg ((mem_maxLDPPolytopeSet_iff.mp c.2).1 y) (zero_le_one.trans ?_)
    by_cases hx : x ∈ y.1
    · rw [staircaseMatrix_of_mem ε hx]; exact Real.one_le_exp hε
    · rw [staircaseMatrix_of_notMem ε hx]
  col_sum x := by
    simpa [Matrix.vecMul, dotProduct] using congrFun (mem_maxLDPPolytopeSet_iff.mp c.2).2 x

@[simp, grind =] theorem extremalLDPChannel_out {X : Type u} [Fintype X] {ε : ℝ} (hε : 0 ≤ ε)
    (c : MaxLDPPolytope X ε) : (extremalLDPChannel hε c).Out = ProperSubset X := by rfl

@[simp, grind =] theorem extremalLDPChannel_matrix_apply {X : Type u} [Fintype X] {ε : ℝ}
    (hε : 0 ≤ ε) (c : MaxLDPPolytope X ε) (y : ProperSubset X) (x : X) :
    (extremalLDPChannel hε c).matrix y x = c.1 y * staircaseMatrix X ε y x := by rfl

theorem extremalLDPChannel_matrix_row {X : Type u} [Fintype X] {ε : ℝ} (hε : 0 ≤ ε)
    (c : MaxLDPPolytope X ε) (y : ProperSubset X) :
    (extremalLDPChannel hε c).matrix y = c.1 y • staircaseMatrix X ε y := by rfl

private lemma sum_fintype_congr {α M : Type*} [AddCommMonoid M] (i₁ i₂ : Fintype α)
    (f : α → M) :
    @Finset.sum α M _ (@Finset.univ α i₁) f = @Finset.sum α M _ (@Finset.univ α i₂) f := by
  cases Subsingleton.elim i₁ i₂; rfl

/-- For $\varepsilon > 0$ on a nontrivial finite alphabet $X$, every extremal channel
`extremalLDPChannel hε.le c` lies in `maxLDPChannels X ε`. -/
theorem extremalLDPChannel_mem_maxLDPChannels {X : Type u} [Fintype X] [Nontrivial X] {ε : ℝ}
    (hε : 0 < ε) (c : MaxLDPPolytope X ε) :
    extremalLDPChannel hε.le c ∈ maxLDPChannels X ε := by
  rw [mem_maxLDPChannels_iff_isExtremalRayGen hε.le]
  refine ⟨(isEpsLDP_iff_rows_mem_ldpCone (extremalLDPChannel hε.le c)).mpr
      fun (y : ProperSubset X) ↦ ?_,
    fun (y : ProperSubset X) hy_ne ↦ ?_⟩
  · change c.1 y • staircaseMatrix X ε y ∈ ldpCone X ε
    exact (ldpCone X ε).smul_mem (c.2.1 y) (staircaseMatrix_mem_ldpCone hε.le y)
  · change c.1 y • staircaseMatrix X ε y ≠ 0 at hy_ne
    have hcy_pos : 0 < c.1 y := lt_of_le_of_ne (c.2.1 y) fun hc0 ↦ hy_ne (by simp [← hc0])
    exact ((isExtremalRayGen_ldpCone_iff hε).mpr ⟨y, c.1 y, hcy_pos, rfl⟩).2

/-- Blackwell equivalence setoid restricted to `maxLDPChannels X ε`. -/
def maxLDPSetoid (X : Type u) (ε : ℝ) : Setoid (maxLDPChannels X ε) :=
  Setoid.comap Subtype.val (blackwellSetoid X)

@[simp, grind =] theorem maxLDPSetoid_rel {X : Type u} {ε : ℝ} {Q₁ Q₂ : maxLDPChannels X ε} :
    (maxLDPSetoid X ε).r Q₁ Q₂ ↔ BlackwellEquiv Q₁.1 Q₂.1 :=
  blackwellSetoid_rel

/-- Quotient $\max(\mathcal{Q}_{X, \varepsilon}) / {\sim}$ of maximal $\varepsilon$-LDP channels
modulo mutual Blackwell dominance. -/
abbrev MaxLDPQuotient (X : Type u) (ε : ℝ) : Type (u + 1) := Quotient (maxLDPSetoid X ε)

/-- **Injectivity of $Q_{\mathrm{ex}}^{(\cdot)}$**: for $\varepsilon > 0$ on a nontrivial finite
alphabet $X$, two extremal LDP channels are Blackwell-equivalent if and only if their weight vectors
coincide. -/
theorem blackwellEquiv_extremalLDPChannel_iff {X : Type u} [Fintype X] [Nontrivial X] {ε : ℝ}
    (hε : 0 < ε) {c c' : MaxLDPPolytope X ε} :
    BlackwellEquiv (extremalLDPChannel hε.le c) (extremalLDPChannel hε.le c') ↔ c = c' := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ BlackwellEquiv.refl _⟩
  obtain ⟨W₀, hW₀, hW₀_eq⟩ := blackwellDom_iff.mp (blackwellEquiv_iff.mp heq).1
  let W : Matrix (ProperSubset X) (ProperSubset X) ℝ := W₀
  have hW_nn : ∀ y z : ProperSubset X, 0 ≤ W y z := hW₀.nonneg
  have hW_col : ∀ z : ProperSubset X, ∑ y : ProperSubset X, W y z = 1 := fun z ↦
    (sum_fintype_congr (instFintypeProperSubset X)
      (instFintypeFiniteChannelOut (extremalLDPChannel hε.le c)) (fun y ↦ W y z)).trans
      (hW₀.col_sum z)
  have hW_entry : ∀ (y : ProperSubset X) (x : X),
      c.1 y * staircaseMatrix X ε y x =
        ∑ z : ProperSubset X, W y z * (c'.1 z * staircaseMatrix X ε z x) := fun y x ↦ by
    let y₀ : (extremalLDPChannel hε.le c).Out := y
    have hx := congrFun (congrFun hW₀_eq y₀) x
    rw [Matrix.mul_apply] at hx
    exact hx.trans (sum_fintype_congr
      (instFintypeFiniteChannelOut (extremalLDPChannel hε.le c')) (instFintypeProperSubset X)
      (fun z ↦ W y z * (c'.1 z * staircaseMatrix X ε z x)))
  have hS_cone : ∀ z : ProperSubset X, staircaseMatrix X ε z ∈ ldpCone X ε :=
    staircaseMatrix_mem_ldpCone hε.le
  have hS_ext : ∀ z : ProperSubset X,
      staircaseMatrix X ε z ≠ 0 ∧ (ℝ ∙₊ staircaseMatrix X ε z).IsFaceOf (ldpCone X ε) :=
    fun z ↦ (isExtremalRayGen_ldpCone_iff hε).mpr ⟨z, 1, one_pos, (one_smul _ _).symm⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hoff_diag : ∀ y z : ProperSubset X, z ≠ y → W y z * c'.1 z = 0 := fun y z hzy ↦ by
    by_contra hprod_ne
    have hprod_pos : 0 < W y z * c'.1 z :=
      lt_of_le_of_ne (mul_nonneg (hW_nn y z) (c'.2.1 z)) (Ne.symm hprod_ne)
    have hcy_pos : 0 < c.1 y := by
      have hx₀ := hW_entry y x₀
      have hle : W y z * (c'.1 z * staircaseMatrix X ε z x₀) ≤
          ∑ z' : ProperSubset X, W y z' * (c'.1 z' * staircaseMatrix X ε z' x₀) :=
        Finset.single_le_sum
          (fun z' _ ↦ mul_nonneg (hW_nn y z')
            (mul_nonneg (c'.2.1 z') (staircaseMatrix_pos ε z' x₀).le))
          (Finset.mem_univ z)
      have hterm_pos : 0 < W y z * (c'.1 z * staircaseMatrix X ε z x₀) := by
        rw [← mul_assoc]; exact mul_pos hprod_pos (staircaseMatrix_pos ε z x₀)
      exact pos_of_mul_pos_left (by linarith) (staircaseMatrix_pos ε y x₀).le
    have hcy_ext : (c.1 y • staircaseMatrix X ε y ≠ 0) ∧
        (ℝ ∙₊ (c.1 y • staircaseMatrix X ε y)).IsFaceOf (ldpCone X ε) :=
      (extremalRayGen_smul_iff hcy_pos).mpr (hS_ext y)
    have hsum_mem : ∑ z' : ProperSubset X,
        (W y z' * c'.1 z') • staircaseMatrix X ε z' ∈ (ℝ ∙₊ (c.1 y • staircaseMatrix X ε y)) := by
      have hrow : ∑ z' : ProperSubset X, (W y z' * c'.1 z') • staircaseMatrix X ε z' =
          c.1 y • staircaseMatrix X ε y := funext fun x ↦ by
        have hx := hW_entry y x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
        exact hx.symm
      exact hrow ▸ PointedCone.subset_hull (Set.mem_singleton _)
    have hz_mem : staircaseMatrix X ε z ∈ (ℝ ∙₊ (c.1 y • staircaseMatrix X ε y)) :=
      hcy_ext.2.mem_of_sum_smul_mem hS_cone
        (fun z' ↦ mul_nonneg (hW_nn y z') (c'.2.1 z')) hsum_mem z hprod_pos
    rw [ray_smul_eq_ray hcy_pos] at hz_mem
    have hz_ne : staircaseMatrix X ε z ≠ 0 := fun h0 ↦
      (staircaseMatrix_pos ε z x₀).ne' (congrFun h0 x₀)
    obtain ⟨r, hr_pos, hr_eq⟩ := exists_pos_smul_of_mem_ray hz_ne hz_mem
    exact hzy (eq_and_eq_of_smul_staircaseMatrix_eq hε one_pos hr_pos (by simpa using hr_eq)).1
  ext y
  have hdiag : c.1 y = W y y * c'.1 y := by
    have hx₀ := hW_entry y x₀
    rw [Fintype.sum_eq_single y fun z hzy ↦ by
      rw [← mul_assoc, hoff_diag y z hzy, zero_mul], ← mul_assoc] at hx₀
    exact mul_right_cancel₀ (staircaseMatrix_pos ε y x₀).ne' hx₀
  have hcol : c'.1 y = W y y * c'.1 y := by
    calc c'.1 y = (∑ y' : ProperSubset X, W y' y) * c'.1 y := by rw [hW_col y, one_mul]
      _ = ∑ y' : ProperSubset X, W y' y * c'.1 y := Finset.sum_mul ..
      _ = W y y * c'.1 y := Fintype.sum_eq_single y fun y' hy' ↦ hoff_diag y' y hy'.symm
  exact hdiag.trans hcol.symm

/-- **Existence and uniqueness of extremal weight vector**: for $\varepsilon > 0$ on a nontrivial
finite alphabet $X$, every $Q \in \max(\mathcal{Q}_{X, \varepsilon})$ is Blackwell-equivalent to
$Q_{\mathrm{ex}}^{(c)}$ for a unique $c \in \mathcal{S}_{X, \varepsilon}$. -/
theorem existsUnique_maxLDPPolytope_blackwellEquiv {X : Type u} [Fintype X] [Nontrivial X]
    {ε : ℝ} (hε : 0 < ε) {Q : FiniteChannel X} (hQ : Q ∈ maxLDPChannels X ε) :
    ∃! c : MaxLDPPolytope X ε, BlackwellEquiv Q (extremalLDPChannel hε.le c) := by
  classical
  obtain ⟨Z₀⟩ := ProperSubset.nonempty (X := X)
  have hQ_ext := (mem_maxLDPChannels_iff_isExtremalRayGen hε.le Q).mp hQ |>.2
  have hrow_ex : ∀ z : Q.Out, ∃ (Z : ProperSubset X) (α : ℝ),
      0 ≤ α ∧ Q.matrix z = α • staircaseMatrix X ε Z := fun z ↦ by
    by_cases hz : Q.matrix z = 0
    · exact ⟨Z₀, 0, le_rfl, by simp [hz]⟩
    · obtain ⟨Z, α, hα_pos, hEq⟩ := (isExtremalRayGen_ldpCone_iff hε).mp ⟨hz, hQ_ext z hz⟩
      exact ⟨Z, α, hα_pos.le, hEq⟩
  choose idx α hα_nn hQ_row using hrow_ex
  let cvec : ProperSubset X → ℝ := fun y ↦ ∑ z : Q.Out, (idx ⁻¹' {y}).indicator α z
  have hc_mem : cvec ∈ maxLDPPolytopeSet X ε := mem_maxLDPPolytopeSet_iff.mpr
    ⟨fun y ↦ Finset.sum_nonneg fun z _ ↦ Set.indicator_nonneg (fun _ _ ↦ hα_nn _) z,
     funext fun x ↦ by
      simp only [Matrix.vecMul, dotProduct, Pi.one_apply, cvec, Set.indicator_apply,
        Set.mem_preimage, Set.mem_singleton_iff, ← Finset.sum_filter, Finset.sum_mul]
      have hsum : ∑ y : ProperSubset X,
          ∑ z ∈ Finset.univ.filter (fun z ↦ idx z = y), α z * staircaseMatrix X ε y x =
          ∑ y : ProperSubset X,
            ∑ z ∈ Finset.univ.filter (fun z ↦ idx z = y), Q.matrix z x :=
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z hz ↦ by
          simpa [(Finset.mem_filter.mp hz).2] using (congrFun (hQ_row z) x).symm
      rw [hsum, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
      exact Q.col_sum x⟩
  let c : MaxLDPPolytope X ε := ⟨cvec, hc_mem⟩
  have hequiv : BlackwellEquiv Q (extremalLDPChannel hε.le c) :=
    blackwellEquiv_of_rowGather Q (extremalLDPChannel hε.le c) (staircaseMatrix X ε) idx α hα_nn
      hQ_row fun _ ↦ rfl
  exact ⟨c, hequiv, fun _ hc' ↦
    (blackwellEquiv_extremalLDPChannel_iff hε).mp (hc'.symm.trans hequiv)⟩

/-- **Theorem 5** (`\label{thm:extremal_LDP_is_max}`): for $\varepsilon > 0$ on a nontrivial
finite alphabet $X$, the extremal channel map $c \mapsto [Q_{\mathrm{ex}}^{(c)}]_\sim$ is a
bijection between $\mathcal{S}_{X, \varepsilon}$ and $\max(\mathcal{Q}_{X, \varepsilon}) / {\sim}$.
-/
noncomputable def extremalLDPEquiv {X : Type u} [Fintype X] [Nontrivial X] {ε : ℝ}
    (hε : 0 < ε) : MaxLDPPolytope X ε ≃ MaxLDPQuotient X ε :=
  Equiv.ofBijective
    (fun c ↦ Quotient.mk (maxLDPSetoid X ε)
      ⟨extremalLDPChannel hε.le c, extremalLDPChannel_mem_maxLDPChannels hε c⟩)
    ⟨fun _ _ hEq ↦
      (blackwellEquiv_extremalLDPChannel_iff hε).mp (maxLDPSetoid_rel.mp (Quotient.exact hEq)),
     fun q ↦ Quotient.inductionOn q fun ⟨_, hQ⟩ ↦
      let ⟨c, hc, _⟩ := existsUnique_maxLDPPolytope_blackwellEquiv hε hQ
      ⟨c, Quotient.sound (maxLDPSetoid_rel.mpr hc.symm)⟩⟩

@[simp, grind =] theorem extremalLDPEquiv_apply {X : Type u} [Fintype X] [Nontrivial X] {ε : ℝ}
    (hε : 0 < ε) (c : MaxLDPPolytope X ε) :
    extremalLDPEquiv hε c =
      Quotient.mk (maxLDPSetoid X ε)
        ⟨extremalLDPChannel hε.le c, extremalLDPChannel_mem_maxLDPChannels hε c⟩ := by rfl

/-! ### 6. Binary randomized response when $|X| = 2$ (Corollary 6) -/

/-- Binary randomized response channel on a two-element alphabet $X$ (`Fintype.card X = 2`), with
transition probabilities $\frac{e^\varepsilon}{e^\varepsilon + 1}$ on the diagonal and
$\frac{1}{e^\varepsilon + 1}$ off the diagonal. -/
@[expose] noncomputable def binaryRRChannel (X : Type u) [Fintype X] {ε : ℝ}
    (hcard : Fintype.card X = 2) (hε : 0 ≤ ε) : FiniteChannel X :=
  let _ := Classical.decEq X
  { Out := X
    matrix := Matrix.of fun y x ↦ (1 / (Real.exp ε + 1)) * if y = x then Real.exp ε else 1
    nonneg := fun y x ↦ by
      have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
      simp only [Matrix.of_apply]; refine mul_nonneg (by positivity) ?_; split_ifs <;> linarith
    col_sum := fun x ↦ by
      have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
      have hpos : 0 < Real.exp ε + 1 := by linarith
      simp only [Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [↓reduceIte]
      have herase : ∑ y ∈ (Finset.univ : Finset X).erase x,
          (1 / (Real.exp ε + 1)) * (if y = x then Real.exp ε else 1) =
          1 / (Real.exp ε + 1) := by
        have hterm : ∀ y ∈ (Finset.univ : Finset X).erase x,
            (1 / (Real.exp ε + 1)) * (if y = x then Real.exp ε else 1) =
            1 / (Real.exp ε + 1) := fun y hy ↦ by
          simp [(Finset.mem_erase.mp hy).1]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]; norm_num
      rw [herase]; linarith [one_div_mul_cancel hpos.ne'] }

@[simp, grind =] theorem binaryRRChannel_out (X : Type u) [Fintype X] {ε : ℝ}
    (hcard : Fintype.card X = 2) (hε : 0 ≤ ε) :
    (binaryRRChannel X hcard hε).Out = X := by rfl

/-- Explicit `Fin 2` transition matrix formula for `binaryRRChannel (Fin 2) rfl hε`. -/
theorem binaryRRChannel_matrix_fin_two {ε : ℝ} (hε : 0 ≤ ε) :
    (binaryRRChannel (Fin 2) rfl hε).matrix =
      Matrix.of fun i j : Fin 2 ↦ (1 / (Real.exp ε + 1)) * if i = j then Real.exp ε else 1 := by
  ext i j; dsimp [binaryRRChannel]; by_cases h : i = j <;> simp [h]

/-- **Corollary 6**: when $|X| = 2$ and $\varepsilon > 0$, a channel $Q$ belongs to
`maxLDPChannels X ε` if and only if $Q$ is Blackwell-equivalent to binary randomized response
`binaryRRChannel X hcard hε.le`. -/
theorem mem_maxLDPChannels_iff_blackwellEquiv_binaryRR {X : Type u} [Fintype X]
    (hcard : Fintype.card X = 2) {ε : ℝ} (hε : 0 < ε) (Q : FiniteChannel X) :
    Q ∈ maxLDPChannels X ε ↔ BlackwellEquiv Q (binaryRRChannel X hcard hε.le) := by
  classical
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let toProper : X → ProperSubset X := fun z ↦
    ⟨{z}, Finset.singleton_nonempty z, fun huniv ↦ by
      have hc := congrArg Finset.card huniv
      simp only [Finset.card_singleton, Finset.card_univ, hcard] at hc; omega⟩
  have hbij : Function.Bijective toProper := by
    refine ⟨fun _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h), fun Z ↦ ?_⟩
    have hge : 1 ≤ Z.1.card := Finset.one_le_card.mpr Z.2.1
    have hle : Z.1.card ≤ Fintype.card X := Finset.card_le_univ Z.1
    have hne : Z.1.card ≠ Fintype.card X := mt (Finset.card_eq_iff_eq_univ Z.1).mp Z.2.2
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show Z.1.card = 1 by omega)
    exact ⟨z, Subtype.ext hz.symm⟩
  let e : X ≃ ProperSubset X := Equiv.ofBijective toProper hbij
  have he_apply : ∀ z : X, (e z).1 = {z} := fun _ ↦ rfl
  have hexp_pos : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  let c₀vec : ProperSubset X → ℝ := fun _ ↦ 1 / (Real.exp ε + 1)
  have hc₀_mem : c₀vec ∈ maxLDPPolytopeSet X ε := mem_maxLDPPolytopeSet_iff.mpr
    ⟨fun _ ↦ div_nonneg zero_le_one hexp_pos.le, funext fun x ↦ by
      simp only [Matrix.vecMul, dotProduct, Pi.one_apply, c₀vec]
      rw [← e.sum_comp, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        staircaseMatrix_of_mem ε (by simp [he_apply])]
      have herase : ∑ z ∈ (Finset.univ : Finset X).erase x,
          (1 / (Real.exp ε + 1)) * staircaseMatrix X ε (e z) x = 1 / (Real.exp ε + 1) := by
        have hterm : ∀ z ∈ (Finset.univ : Finset X).erase x,
            (1 / (Real.exp ε + 1)) * staircaseMatrix X ε (e z) x = 1 / (Real.exp ε + 1) :=
          fun z hz ↦ by
            have hxz : x ≠ z := (Finset.mem_erase.mp hz).1.symm
            rw [staircaseMatrix_of_notMem ε (by simpa [he_apply] using hxz), mul_one]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]; norm_num
      rw [herase]; linarith [one_div_mul_cancel hexp_pos.ne']⟩
  let c₀ : MaxLDPPolytope X ε := ⟨c₀vec, hc₀_mem⟩
  have hc₀_unique : ∀ c : MaxLDPPolytope X ε, c = c₀ := fun c ↦ by
    obtain ⟨x₁, x₂, hx₁₂⟩ := exists_pair_ne X
    have huniv : (Finset.univ : Finset X) = {x₁, x₂} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, hcard, Finset.card_pair hx₁₂])).symm
    have hcol₁ : c.1 (e x₁) * Real.exp ε + c.1 (e x₂) = 1 := by
      have h := congrFun c.2.2 x₁
      simp only [Matrix.vecMul, dotProduct, Pi.one_apply] at h
      rw [← e.sum_comp, huniv, Finset.sum_pair hx₁₂,
        staircaseMatrix_of_mem ε (by simp [he_apply]),
        staircaseMatrix_of_notMem ε (by simpa [he_apply] using hx₁₂), mul_one] at h
      exact h
    have hcol₂ : c.1 (e x₁) + c.1 (e x₂) * Real.exp ε = 1 := by
      have h := congrFun c.2.2 x₂
      simp only [Matrix.vecMul, dotProduct, Pi.one_apply] at h
      rw [← e.sum_comp, huniv, Finset.sum_pair hx₁₂,
        staircaseMatrix_of_notMem ε (by simpa [he_apply] using hx₁₂.symm),
        staircaseMatrix_of_mem ε (by simp [he_apply]), mul_one] at h
      exact h
    have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
    have hab : c.1 (e x₁) = c.1 (e x₂) := by
      have hsub : (c.1 (e x₁) - c.1 (e x₂)) * (Real.exp ε - 1) = 0 := by linarith
      nlinarith
    have ha_val : c.1 (e x₁) = 1 / (Real.exp ε + 1) :=
      eq_one_div_of_mul_eq_one_left (by linarith)
    ext y
    obtain ⟨z, rfl⟩ : ∃ z : X, e z = y := ⟨e.symm y, e.apply_symm_apply y⟩
    rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ z) with rfl | hz₂
    · exact ha_val
    · rw [Finset.mem_singleton.mp hz₂, ← hab]; exact ha_val
  let e' : (binaryRRChannel X hcard hε.le).Out ≃ ProperSubset X := e
  have hmat_eq : ∀ (y : ProperSubset X) (x : X),
      ((binaryRRChannel X hcard hε.le).relabel e').matrix y x =
        (extremalLDPChannel hε.le c₀).matrix y x := fun y x ↦ by
    have hy : y.1 = {e.symm y} :=
      (congrArg Subtype.val (e.apply_symm_apply y)).symm.trans (he_apply (e.symm y))
    rw [FiniteChannel.relabel_matrix_apply, extremalLDPChannel_matrix_apply]
    change (1 / (Real.exp ε + 1)) * (if e.symm y = x then Real.exp ε else 1) =
      (1 / (Real.exp ε + 1)) * staircaseMatrix X ε y x
    by_cases h : e.symm y = x
    · simp only [h, ↓reduceIte]
      rw [staircaseMatrix_of_mem ε (by simp [hy, h])]
    · simp only [h, ↓reduceIte]
      rw [staircaseMatrix_of_notMem ε (by simpa [hy, eq_comm] using h)]
  have hRR_equiv : BlackwellEquiv (binaryRRChannel X hcard hε.le) (extremalLDPChannel hε.le c₀) :=
    (blackwellEquiv_relabel (binaryRRChannel X hcard hε.le) e').trans <| blackwellEquiv_iff.mpr
      ⟨blackwellDom_mk (Y₂ := ProperSubset X) (Y₁ := ProperSubset X) rfl rfl 1
        isChannelMatrix_one.nonneg isChannelMatrix_one.col_sum
        (fun y x ↦ by
          rw [Fintype.sum_eq_single y fun y₁ hy₁ ↦ by simp [hy₁.symm],
            Matrix.one_apply_eq, one_mul]
          exact hmat_eq y x),
       blackwellDom_mk (Y₂ := ProperSubset X) (Y₁ := ProperSubset X) rfl rfl 1
        isChannelMatrix_one.nonneg isChannelMatrix_one.col_sum
        (fun y x ↦ by
          rw [Fintype.sum_eq_single y fun y₁ hy₁ ↦ by simp [hy₁.symm],
            Matrix.one_apply_eq, one_mul]
          exact (hmat_eq y x).symm)⟩
  have hRR_max : binaryRRChannel X hcard hε.le ∈ maxLDPChannels X ε := by
    have hex_max := extremalLDPChannel_mem_maxLDPChannels hε c₀
    have hRR_ldp : (binaryRRChannel X hcard hε.le).IsEpsLDP ε :=
      FiniteChannel.IsEpsLDP.of_blackwellDom (blackwellEquiv_iff.mp hRR_equiv).1
        ((mem_maxLDPChannels_iff_isExtremalRayGen hε.le _).mp hex_max).1
    exact mem_maxLDPChannels_iff.mpr
      (IsMaximalIn.of_blackwellEquiv (mem_maxLDPChannels_iff.mp hex_max)
        (mem_epsLDPChannels_iff.mpr hRR_ldp) hRR_equiv.symm)
  refine ⟨fun hQ ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨c, hc, _⟩ := existsUnique_maxLDPPolytope_blackwellEquiv hε hQ
    exact (hc₀_unique c ▸ hc).trans hRR_equiv.symm
  · have hQ_ldp : Q.IsEpsLDP ε :=
      FiniteChannel.IsEpsLDP.of_blackwellDom (blackwellEquiv_iff.mp heq).1
        ((mem_maxLDPChannels_iff_isExtremalRayGen hε.le _).mp hRR_max).1
    exact mem_maxLDPChannels_iff.mpr
      (IsMaximalIn.of_blackwellEquiv (mem_maxLDPChannels_iff.mp hRR_max)
        (mem_epsLDPChannels_iff.mpr hQ_ldp) heq.symm)

end Papers.arxiv_2605_02319

end
