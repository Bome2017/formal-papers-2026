module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Krhac, Frederic P. Schuller,
   "High-resolution decomposition of canonical Hamiltonian systems", arXiv:2607.20740 (v1),
   https://arxiv.org/abs/2607.20740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Papers.arxiv_2607_20740.MultiIndex

/-!
# Merging of Bundles with Overlapping Base Manifolds

This module formalizes Section 3.4 of Kaja Krhac and Frederic P. Schuller, *High-resolution
decomposition of canonical Hamiltonian systems* (`arXiv:2607.20740v1`):

1. **Soldered bundle sum `C \solder D`**: given bundles `projC : C → \prod_a U_{i_a}` and
   `projD : D → \prod_b U_{j_b}` over strictly increasing multi-indices `i` and `j`,
   `SolderBundle` defines the total space `\{(c, d) \in C \times D \mid \forall (a, b) \in L_{i,j},
   (\pi^C(c))_a = (\pi^D(d))_b\}` and `solderProj` constructs its well-defined projection onto
   `\prod_m U_{k_m}` where `k = solderUnion i j`.
2. **Fiber equivalence, rank additivity, and dimension formula**: `solderFiberEquiv`,
   `finrank_solderFiber_of_linearEquiv` (`\mathrm{rank}(C \solder D) = \mathrm{rank}\, C +
   \mathrm{rank}\, D`), and `solder_dim_identity`
   (`\dim(C \solder D) = \dim C + \dim D - \sum_{(r,s) \in L_{i,j}} \dim U_{i_r}`).
3. **Limit cases and associativity**: `solderDisjointEquiv` (reducing to the Cartesian product
   bundle `C \times D` when `i` and `j` share no indices), `solderWhitneyEquiv` (reducing to the
   Whitney sum `C \oplus D` when `i = j`), and `solderAssocEquiv`
   (`(C \solder D) \solder E \simeq C \solder (D \solder E)`).
4. **Total soldered bundle `\bigsolder_{i \in \mathcal{I}} P_i`**: `TotalSolderedBundle` and
   `totalSolderedBundleEquiv`, identifying the `2^N - 1`-fold soldered total port space with the
   bundle over `\prod_{n=1}^N U_n` whose fiber over `u` is the product of the fibers of `P_i`
   over `(u_{i_1}, \dots, u_{i_r})`.

## Main declarations

- `Papers.«arxiv-2607.20740».SolderBundle`, `Papers.«arxiv-2607.20740».solderProj`,
  `Papers.«arxiv-2607.20740».solderProj_of_left`, `Papers.«arxiv-2607.20740».solderProj_of_right`.
- `Papers.«arxiv-2607.20740».solderFiberEquiv`,
  `Papers.«arxiv-2607.20740».finrank_solderFiber_of_linearEquiv`,
  `Papers.«arxiv-2607.20740».solder_dim_identity`.
- `Papers.«arxiv-2607.20740».solderDisjointEquiv`,
  `Papers.«arxiv-2607.20740».solderWhitneyEquiv`,
  `Papers.«arxiv-2607.20740».solderAssocEquiv`.
- `Papers.«arxiv-2607.20740».TotalSolderedBundle`,
  `Papers.«arxiv-2607.20740».totalSolderedBundleEquiv`.

## Source correspondence

- `main.tex`: Section 3.4 (`\label{sec:bundlemerging}`,
  `\label{solder}`, `\label{AsolderBtotalspace}`, `\label{solderedprojection}`,
  `\label{solderdim}`), Section 4.2 (`\label{totalps}`).
-/

@[expose] public section

namespace Papers.arxiv_2607_20740

open Finset

private theorem rec_heq {α : Type*} {β : α → Type*} {a b : α} (x : β a) (h : a = b) :
    HEq (h ▸ x) x := by
  subst h
  rfl

/-! ### Binary soldered bundle sum -/

section BinarySolder

variable {N r s : ℕ} {U : Fin N → Type*} {C D : Type*}
  {i : MultiIndex N r} {j : MultiIndex N s}
  (projC : C → ∀ a : Fin r, U (i.1 a))
  (projD : D → ∀ b : Fin s, U (j.1 b))

/-- Total space `C \solder D` of the soldered sum of two bundles `projC : C → \prod_a U_{i_a}`
and `projD : D → \prod_b U_{j_b}` over overlapping base indices `L_{i,j}`. -/
def SolderBundle : Type _ :=
  { p : C × D // ∀ (q : Fin r × Fin s) (hq : q ∈ locationsSet i j),
      projC p.1 q.1 = ((mem_locationsSet i j q).mp hq) ▸ projD p.2 q.2 }

/-- Extensionality for elements of `SolderBundle`. -/
@[ext]
theorem SolderBundle.ext {w₁ w₂ : SolderBundle projC projD}
    (h1 : w₁.1.1 = w₂.1.1) (h2 : w₁.1.2 = w₂.1.2) : w₁ = w₂ :=
  Subtype.ext (Prod.ext h1 h2)

/-- The soldered bundle projection `\pi^{C \solder D} : C \solder D \to \prod_m U_{k_m}` onto the
union base `k = solderUnion i j`. -/
noncomputable def solderProj (w : SolderBundle projC projD)
    (m : Fin (unionFinset i j).card) : U ((solderUnion i j).1 m) := by
  classical
  exact if hL : ∃ a : Fin r, i.1 a = (solderUnion i j).1 m then
    (Classical.choose_spec hL) ▸ projC w.1.1 (Classical.choose hL)
  else
    let hR : ∃ b : Fin s, j.1 b = (solderUnion i j).1 m :=
      (mem_solderUnion_cases i j m).resolve_left hL
    (Classical.choose_spec hR) ▸ projD w.1.2 (Classical.choose hR)

/-- When `(solderUnion i j).1 m = i.1 a`, `solderProj w m` equals `projC w.1.1 a` (up to index
equality). -/
theorem solderProj_of_left (w : SolderBundle projC projD)
    {m : Fin (unionFinset i j).card} {a : Fin r} (ha : i.1 a = (solderUnion i j).1 m) :
    solderProj projC projD w m = ha ▸ projC w.1.1 a := by
  classical
  have hL : ∃ a' : Fin r, i.1 a' = (solderUnion i j).1 m := ⟨a, ha⟩
  simp only [solderProj, hL, ↓reduceDIte]
  have ha_eq : Classical.choose hL = a :=
    i.2.injective ((Classical.choose_spec hL).trans ha.symm)
  subst ha_eq
  rfl

/-- When `(solderUnion i j).1 m = j.1 b`, `solderProj w m` equals `projD w.1.2 b` (up to index
equality). -/
theorem solderProj_of_right (w : SolderBundle projC projD)
    {m : Fin (unionFinset i j).card} {b : Fin s} (hb : j.1 b = (solderUnion i j).1 m) :
    solderProj projC projD w m = hb ▸ projD w.1.2 b := by
  classical
  by_cases hL : ∃ a : Fin r, i.1 a = (solderUnion i j).1 m
  · rcases hL with ⟨a, ha⟩
    rw [solderProj_of_left projC projD w ha]
    have hab : (a, b) ∈ locationsSet i j :=
      (mem_locationsSet i j (a, b)).mpr (ha.trans hb.symm)
    have hval := w.2 (a, b) hab
    have h1 : HEq (ha ▸ projC w.1.1 a) (projC w.1.1 a) := rec_heq _ ha
    have h2 : HEq (((mem_locationsSet i j (a, b)).mp hab) ▸ projD w.1.2 b) (projD w.1.2 b) :=
      rec_heq _ _
    have h3 : HEq (hb ▸ projD w.1.2 b) (projD w.1.2 b) := rec_heq _ hb
    exact eq_of_heq (h1.trans ((heq_of_eq hval).trans (h2.trans h3.symm)))
  · simp only [solderProj, hL, ↓reduceDIte]
    have hR : ∃ b' : Fin s, j.1 b' = (solderUnion i j).1 m :=
      (mem_solderUnion_cases i j m).resolve_left hL
    have hb_eq : Classical.choose hR = b :=
      j.2.injective ((Classical.choose_spec hR).trans hb.symm)
    subst hb_eq
    rfl

/-! ### Fiber decomposition, rank additivity, and dimension identity -/

/-- Pull back a base point `u : \prod_m U_{(solderUnion i j).1 m}` along the left multi-index `i`.
-/
noncomputable def restrictBaseLeft
    (u : ∀ m : Fin (unionFinset i j).card, U ((solderUnion i j).1 m))
    (a : Fin r) : U (i.1 a) :=
  let m := (existsUnique_solderUnion_left i j a).choose
  have hm : (solderUnion i j).1 m = i.1 a := (existsUnique_solderUnion_left i j a).choose_spec.1
  hm ▸ u m

/-- Pull back a base point `u : \prod_m U_{(solderUnion i j).1 m}` along the right multi-index `j`.
-/
noncomputable def restrictBaseRight
    (u : ∀ m : Fin (unionFinset i j).card, U ((solderUnion i j).1 m))
    (b : Fin s) : U (j.1 b) :=
  let m := (existsUnique_solderUnion_right i j b).choose
  have hm : (solderUnion i j).1 m = j.1 b := (existsUnique_solderUnion_right i j b).choose_spec.1
  hm ▸ u m

/-- On common factor indices `(a, b) ∈ locationsSet i j`, `restrictBaseLeft u a` and
`restrictBaseRight u b` agree. -/
theorem restrictBaseLeft_eq_restrictBaseRight
    (u : ∀ m : Fin (unionFinset i j).card, U ((solderUnion i j).1 m))
    {q : Fin r × Fin s} (hq : q ∈ locationsSet i j) :
    restrictBaseLeft u q.1 = ((mem_locationsSet i j q).mp hq) ▸ restrictBaseRight u q.2 := by
  dsimp only [restrictBaseLeft, restrictBaseRight]
  set m₁ := (existsUnique_solderUnion_left i j q.1).choose
  have hm₁ : (solderUnion i j).1 m₁ = i.1 q.1 :=
    (existsUnique_solderUnion_left i j q.1).choose_spec.1
  set m₂ := (existsUnique_solderUnion_right i j q.2).choose
  have hm₂ : (solderUnion i j).1 m₂ = j.1 q.2 :=
    (existsUnique_solderUnion_right i j q.2).choose_spec.1
  have hij : i.1 q.1 = j.1 q.2 := (mem_locationsSet i j q).mp hq
  have hm12 : m₁ = m₂ := (solderUnion i j).2.injective (hm₁.trans (hij.trans hm₂.symm))
  have h1 : HEq (hm₁ ▸ u m₁) (u m₁) := rec_heq (u m₁) hm₁
  have h2 : HEq (hm₂ ▸ u m₂) (u m₂) := rec_heq (u m₂) hm₂
  have h3 : HEq (hij ▸ (hm₂ ▸ u m₂)) (hm₂ ▸ u m₂) := rec_heq (hm₂ ▸ u m₂) hij.symm
  have hu : HEq (u m₁) (u m₂) := by rw [hm12]
  exact eq_of_heq (h1.trans (hu.trans (h2.symm.trans h3.symm)))

/-- **Fiber decomposition of `C \solder D`**: the fiber of `C \solder D` over `u` is canonically
equivalent to the product of the fiber of `C` over `restrictBaseLeft u` and the fiber of `D` over
`restrictBaseRight u`. -/
noncomputable def solderFiberEquiv
    (u : ∀ m : Fin (unionFinset i j).card, U ((solderUnion i j).1 m)) :
    { w : SolderBundle projC projD // solderProj projC projD w = u } ≃
      { c : C // projC c = restrictBaseLeft u } × { d : D // projD d = restrictBaseRight u } where
  toFun w :=
    ⟨⟨w.1.1.1, funext fun a ↦ by
      have hm : (solderUnion i j).1 (existsUnique_solderUnion_left i j a).choose = i.1 a :=
        (existsUnique_solderUnion_left i j a).choose_spec.1
      have h1 := solderProj_of_left projC projD w.1 hm.symm
      rw [w.2] at h1
      dsimp only [restrictBaseLeft]
      have hL : HEq (hm.symm ▸ projC w.1.1.1 a) (projC w.1.1.1 a) :=
        rec_heq (projC w.1.1.1 a) hm.symm
      have hR : HEq (hm ▸ u (existsUnique_solderUnion_left i j a).choose)
          (u (existsUnique_solderUnion_left i j a).choose) :=
        rec_heq (u (existsUnique_solderUnion_left i j a).choose) hm
      exact eq_of_heq (hL.symm.trans ((heq_of_eq h1).symm.trans hR.symm))⟩,
     ⟨w.1.1.2, funext fun b ↦ by
      have hm : (solderUnion i j).1 (existsUnique_solderUnion_right i j b).choose = j.1 b :=
        (existsUnique_solderUnion_right i j b).choose_spec.1
      have h1 := solderProj_of_right projC projD w.1 hm.symm
      rw [w.2] at h1
      dsimp only [restrictBaseRight]
      have hL : HEq (hm.symm ▸ projD w.1.1.2 b) (projD w.1.1.2 b) :=
        rec_heq (projD w.1.1.2 b) hm.symm
      have hR : HEq (hm ▸ u (existsUnique_solderUnion_right i j b).choose)
          (u (existsUnique_solderUnion_right i j b).choose) :=
        rec_heq (u (existsUnique_solderUnion_right i j b).choose) hm
      exact eq_of_heq (hL.symm.trans ((heq_of_eq h1).symm.trans hR.symm))⟩⟩
  invFun p :=
    let w₀ : SolderBundle projC projD := ⟨(p.1.1, p.2.1), fun q hq ↦ by
      rw [p.1.2, p.2.2]
      exact restrictBaseLeft_eq_restrictBaseRight u hq⟩
    ⟨w₀, funext fun m ↦ by
      rcases mem_solderUnion_cases i j m with ⟨a, ha⟩ | ⟨b, hb⟩
      · rw [solderProj_of_left projC projD w₀ ha]
        change ha ▸ projC p.1.1 a = u m
        rw [p.1.2]
        dsimp only [restrictBaseLeft]
        set m' := (existsUnique_solderUnion_left i j a).choose
        have hm' : (solderUnion i j).1 m' = i.1 a :=
          (existsUnique_solderUnion_left i j a).choose_spec.1
        have hmm : m' = m := (solderUnion i j).2.injective (hm'.trans ha)
        have h1 : HEq (ha ▸ (hm' ▸ u m')) (hm' ▸ u m') := rec_heq (hm' ▸ u m') ha
        have h2 : HEq (hm' ▸ u m') (u m') := rec_heq (u m') hm'
        have hu : HEq (u m') (u m) := by rw [hmm]
        exact eq_of_heq (h1.trans (h2.trans hu))
      · rw [solderProj_of_right projC projD w₀ hb]
        change hb ▸ projD p.2.1 b = u m
        rw [p.2.2]
        dsimp only [restrictBaseRight]
        set m' := (existsUnique_solderUnion_right i j b).choose
        have hm' : (solderUnion i j).1 m' = j.1 b :=
          (existsUnique_solderUnion_right i j b).choose_spec.1
        have hmm : m' = m := (solderUnion i j).2.injective (hm'.trans hb)
        have h1 : HEq (hb ▸ (hm' ▸ u m')) (hm' ▸ u m') := rec_heq (hm' ▸ u m') hb
        have h2 : HEq (hm' ▸ u m') (u m') := rec_heq (u m') hm'
        have hu : HEq (u m') (u m) := by rw [hmm]
        exact eq_of_heq (h1.trans (h2.trans hu))⟩
  left_inv w := by
    ext <;> rfl
  right_inv p := by
    ext <;> rfl

/-- Fiber of `C \solder D` over `u`. -/
abbrev SolderFiber (u : ∀ m : Fin (unionFinset i j).card, U ((solderUnion i j).1 m)) : Type _ :=
  { w : SolderBundle projC projD // solderProj projC projD w = u }

/-- Fiber of `C` over the left restriction of `u`. -/
abbrev LeftSolderFiber
    (u : ∀ m : Fin (unionFinset i j).card, U ((solderUnion i j).1 m)) : Type _ :=
  { c : C // projC c = restrictBaseLeft u }

/-- Fiber of `D` over the right restriction of `u`. -/
abbrev RightSolderFiber
    (u : ∀ m : Fin (unionFinset i j).card, U ((solderUnion i j).1 m)) : Type _ :=
  { d : D // projD d = restrictBaseRight u }

/-- When the fibers of `C`, `D`, and `C \solder D` over `u` carry compatible real vector space
structures (with `solderFiberEquiv` linear), the fiber of `C \solder D` is linearly isomorphic to
the direct sum of the fibers of `C` and `D`, giving rank additivity
`\mathrm{rank}(C \solder D) = \mathrm{rank}\, C + \mathrm{rank}\, D`. -/
theorem finrank_solderFiber_of_linearEquiv
    (u : ∀ m : Fin (unionFinset i j).card, U ((solderUnion i j).1 m))
    [AddCommGroup (SolderFiber projC projD u)]
    [Module ℝ (SolderFiber projC projD u)]
    [AddCommGroup (LeftSolderFiber projC u)]
    [Module ℝ (LeftSolderFiber projC u)]
    [Module.Finite ℝ (LeftSolderFiber projC u)]
    [AddCommGroup (RightSolderFiber projD u)]
    [Module ℝ (RightSolderFiber projD u)]
    [Module.Finite ℝ (RightSolderFiber projD u)]
    (e : SolderFiber projC projD u ≃ₗ[ℝ]
      LeftSolderFiber projC u × RightSolderFiber projD u) :
    Module.finrank ℝ (SolderFiber projC projD u) =
      Module.finrank ℝ (LeftSolderFiber projC u) +
        Module.finrank ℝ (RightSolderFiber projD u) := by
  rw [e.finrank_eq, Module.finrank_prod]

/-- **Dimension formula for `C \solder D`** (`eq. 543`):
`\dim(C \solder D) = \dim C + \dim D - \sum_{(a, b) \in L_{i,j}} \dim U_{i_a}` whenever
`\dim C = \mathrm{rank}\, C + \sum_a \dim U_{i_a}` and
`\dim D = \mathrm{rank}\, D + \sum_b \dim U_{j_b}`. -/
theorem solder_dim_identity (dimU : Fin N → ℕ) (rankC rankD : ℕ) :
    let dimC := rankC + ∑ a : Fin r, dimU (i.1 a)
    let dimD := rankD + ∑ b : Fin s, dimU (j.1 b)
    let dimOverlap := ∑ q ∈ locationsSet i j, dimU (i.1 q.1)
    let dimBase := ∑ m : Fin (unionFinset i j).card, dimU ((solderUnion i j).1 m)
    (rankC + rankD) + dimBase + dimOverlap = dimC + dimD := by
  intro dimC dimD dimOverlap dimBase
  have hL : dimOverlap = ∑ n ∈ i.toFinset ∩ j.toFinset, dimU n := by
    dsimp only [dimOverlap]
    rw [locationsSet_def]
    refine Finset.sum_bij (fun q _ ↦ i.1 q.1) ?_ ?_ ?_ ?_
    · intro q hq
      have hq' := (mem_filter.mp hq).2
      exact mem_inter.mpr ⟨(i.mem_toFinset _).mpr ⟨q.1, rfl⟩,
        (j.mem_toFinset _).mpr ⟨q.2, hq'.symm⟩⟩
    · intro q₁ _ q₂ _ heq
      have ha : q₁.1 = q₂.1 := i.2.injective heq
      have hb : q₁.2 = q₂.2 := by
        apply j.2.injective
        have h1 := (mem_filter.mp ‹q₁ ∈ _›).2
        have h2 := (mem_filter.mp ‹q₂ ∈ _›).2
        exact h1.symm.trans (heq.trans h2)
      exact Prod.ext ha hb
    · intro n hn
      rcases mem_inter.mp hn with ⟨hni, hnj⟩
      rcases (i.mem_toFinset n).mp hni with ⟨a, rfl⟩
      rcases (j.mem_toFinset _).mp hnj with ⟨b, hb⟩
      exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hb.symm⟩, rfl⟩
    · intro _ _
      rfl
  have hi_sum : (∑ a : Fin r, dimU (i.1 a)) = ∑ n ∈ i.toFinset, dimU n := by
    rw [MultiIndex.toFinset_def, Finset.sum_image (fun a _ b _ h ↦ i.2.injective h)]
  have hj_sum : (∑ b : Fin s, dimU (j.1 b)) = ∑ n ∈ j.toFinset, dimU n := by
    rw [MultiIndex.toFinset_def, Finset.sum_image (fun a _ b _ h ↦ j.2.injective h)]
  have hk_sum : dimBase = ∑ n ∈ unionFinset i j, dimU n := by
    dsimp only [dimBase]
    have hbij : (∑ m : Fin (unionFinset i j).card, dimU ((solderUnion i j).1 m)) =
        ∑ n ∈ (solderUnion i j).toFinset, dimU n := by
      rw [MultiIndex.toFinset_def,
        Finset.sum_image (fun a _ b _ h ↦ (solderUnion i j).2.injective h)]
    rw [hbij]
    congr 1
    exact congrArg Subtype.val
      ((multiIndexEquivFinset N (unionFinset i j).card).right_inv ⟨unionFinset i j, rfl⟩)
  dsimp only [dimC, dimD]
  rw [hL, hi_sum, hj_sum, hk_sum, unionFinset_def]
  have hui := Finset.sum_union_inter (s₁ := i.toFinset) (s₂ := j.toFinset) (f := dimU)
  omega

/-! ### Limit cases (disjoint product and Whitney sum) -/

/-- **Disjoint base limit**: when `i` and `j` share no factor indices
(`Disjoint i.toFinset j.toFinset`), `C \solder D` is canonically equivalent to the Cartesian
product bundle `C \times D`. -/
def solderDisjointEquiv (hdisj : Disjoint i.toFinset j.toFinset) :
    SolderBundle projC projD ≃ C × D where
  toFun w := w.1
  invFun p := ⟨p, fun q hq ↦ by
    exfalso
    have hij : i.1 q.1 = j.1 q.2 := (mem_locationsSet i j q).mp hq
    exact disjoint_left.mp hdisj ((i.mem_toFinset _).mpr ⟨q.1, rfl⟩)
      ((j.mem_toFinset _).mpr ⟨q.2, hij.symm⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Identical base limit (Whitney sum)**: when `i = j`, `C \solder D` is canonically equivalent
to the Whitney sum bundle `\{(c, d) \in C \times D \mid \pi^C(c) = \pi^D(d)\}`. -/
def solderWhitneyEquiv (projC' : C → ∀ a : Fin r, U (i.1 a))
    (projD' : D → ∀ a : Fin r, U (i.1 a)) :
    SolderBundle projC' projD' ≃ { p : C × D // projC' p.1 = projD' p.2 } where
  toFun w := ⟨w.1, funext fun a ↦ w.2 (a, a) ((mem_locationsSet i i (a, a)).mpr rfl)⟩
  invFun p := ⟨p.1, fun ⟨a, b⟩ hq ↦ by
    have ha : a = b := i.2.injective ((mem_locationsSet i i (a, b)).mp hq)
    subst ha
    exact congrFun p.2 a⟩
  left_inv _ := rfl
  right_inv _ := rfl

end BinarySolder

/-! ### Associativity of the soldered bundle sum -/

section Associativity

variable {N r s t : ℕ} {U : Fin N → Type*} {C D E : Type*}
  {i : MultiIndex N r} {j : MultiIndex N s} {l : MultiIndex N t}
  (projC : C → ∀ a : Fin r, U (i.1 a))
  (projD : D → ∀ b : Fin s, U (j.1 b))
  (projE : E → ∀ c : Fin t, U (l.1 c))

/-- **Associativity of `\solder`** (`eq. 560`):
`(C \solder D) \solder E \simeq C \solder (D \solder E)`. -/
noncomputable def solderAssocEquiv :
    SolderBundle (solderProj projC projD) projE ≃
      SolderBundle projC (solderProj projD projE) where
  toFun w :=
    ⟨(w.1.1.1.1, ⟨(w.1.1.1.2, w.1.2), fun q hq ↦ by
      have hjk : j.1 q.1 = l.1 q.2 := (mem_locationsSet j l q).mp hq
      obtain ⟨m, hm, _⟩ := existsUnique_solderUnion_right i j q.1
      have hml : (solderUnion i j).1 m = l.1 q.2 := hm.trans hjk
      have hw := w.2 (m, q.2) ((mem_locationsSet (solderUnion i j) l (m, q.2)).mpr hml)
      rw [solderProj_of_right projC projD w.1.1 hm.symm] at hw
      have h_eq : hm.symm ▸ projD w.1.1.1.2 q.1 = hml ▸ projE w.1.2 q.2 := hw
      have h1 : HEq (hm.symm ▸ projD w.1.1.1.2 q.1) (projD w.1.1.1.2 q.1) :=
        rec_heq (projD w.1.1.1.2 q.1) hm.symm
      have h2 : HEq (hml ▸ projE w.1.2 q.2) (projE w.1.2 q.2) := rec_heq (projE w.1.2 q.2) hml.symm
      have h3 : HEq (hjk ▸ projE w.1.2 q.2) (projE w.1.2 q.2) := rec_heq (projE w.1.2 q.2) hjk.symm
      exact eq_of_heq (h1.symm.trans ((heq_of_eq h_eq).trans (h2.trans h3.symm)))⟩),
     fun q hq ↦ by
      rcases q with ⟨a, m'⟩
      rcases mem_solderUnion_cases j l m' with ⟨b, hb⟩ | ⟨c, hc⟩
      · have hij : i.1 a = j.1 b :=
          ((mem_locationsSet i (solderUnion j l) (a, m')).mp hq).trans hb.symm
        obtain ⟨m, hm, _⟩ := existsUnique_solderUnion_left i j a
        rw [solderProj_of_left projD projE _ hb]
        have hleft := solderProj_of_left projC projD w.1.1 hm.symm
        have hright := solderProj_of_right projC projD w.1.1 (hm.trans hij).symm
        have hlr := hleft.symm.trans hright
        have h1 : HEq (hm.symm ▸ projC w.1.1.1.1 a) (projC w.1.1.1.1 a) :=
          rec_heq (projC w.1.1.1.1 a) hm.symm
        have h2 : HEq ((hm.trans hij).symm ▸ projD w.1.1.1.2 b) (projD w.1.1.1.2 b) :=
          rec_heq (projD w.1.1.1.2 b) _
        have h3 : HEq (hb ▸ projD w.1.1.1.2 b) (projD w.1.1.1.2 b) :=
          rec_heq (projD w.1.1.1.2 b) hb
        have h4 : HEq (((mem_locationsSet i (solderUnion j l) (a, m')).mp hq) ▸
            (hb ▸ projD w.1.1.1.2 b)) (hb ▸ projD w.1.1.1.2 b) :=
          rec_heq (hb ▸ projD w.1.1.1.2 b) _
        exact eq_of_heq (h1.symm.trans ((heq_of_eq hlr).trans (h2.trans (h3.symm.trans h4.symm))))
      · have hil : i.1 a = l.1 c :=
          ((mem_locationsSet i (solderUnion j l) (a, m')).mp hq).trans hc.symm
        obtain ⟨m, hm, _⟩ := existsUnique_solderUnion_left i j a
        have hml : (solderUnion i j).1 m = l.1 c := hm.trans hil
        have hw := w.2 (m, c) ((mem_locationsSet (solderUnion i j) l (m, c)).mpr hml)
        rw [solderProj_of_left projC projD w.1.1 hm.symm] at hw
        rw [solderProj_of_right projD projE _ hc]
        have h1 : HEq (hm.symm ▸ projC w.1.1.1.1 a) (projC w.1.1.1.1 a) :=
          rec_heq (projC w.1.1.1.1 a) hm.symm
        have h2 : HEq (hml ▸ projE w.1.2 c) (projE w.1.2 c) := rec_heq (projE w.1.2 c) hml.symm
        have h3 : HEq (hc ▸ projE w.1.2 c) (projE w.1.2 c) := rec_heq (projE w.1.2 c) hc
        have h4 : HEq (((mem_locationsSet i (solderUnion j l) (a, m')).mp hq) ▸
            (hc ▸ projE w.1.2 c)) (hc ▸ projE w.1.2 c) :=
          rec_heq (hc ▸ projE w.1.2 c) _
        exact eq_of_heq (h1.symm.trans ((heq_of_eq hw).trans (h2.trans (h3.symm.trans h4.symm))))⟩
  invFun w :=
    ⟨⟨⟨(w.1.1, w.1.2.1.1), fun q hq ↦ by
      have hij : i.1 q.1 = j.1 q.2 := (mem_locationsSet i j q).mp hq
      obtain ⟨m, hm, _⟩ := existsUnique_solderUnion_left j l q.2
      have him : i.1 q.1 = (solderUnion j l).1 m := hij.trans hm.symm
      have hw := w.2 (q.1, m) ((mem_locationsSet i (solderUnion j l) (q.1, m)).mpr him)
      rw [solderProj_of_left projD projE w.1.2 hm.symm] at hw
      have h0 : HEq (him ▸ (hm.symm ▸ projD w.1.2.1.1 q.2)) (hm.symm ▸ projD w.1.2.1.1 q.2) :=
        rec_heq (hm.symm ▸ projD w.1.2.1.1 q.2) him.symm
      have h1 : HEq (hm.symm ▸ projD w.1.2.1.1 q.2) (projD w.1.2.1.1 q.2) :=
        rec_heq (projD w.1.2.1.1 q.2) hm.symm
      have h2 : HEq (((mem_locationsSet i j q).mp hq) ▸ projD w.1.2.1.1 q.2)
          (projD w.1.2.1.1 q.2) := rec_heq (projD w.1.2.1.1 q.2) _
      exact eq_of_heq ((heq_of_eq hw).trans (h0.trans (h1.trans h2.symm)))⟩,
      w.1.2.1.2⟩,
     fun q hq ↦ by
      have hml : (solderUnion i j).1 q.1 = l.1 q.2 := (mem_locationsSet (solderUnion i j) l q).mp hq
      obtain ⟨m', hm', _⟩ := existsUnique_solderUnion_right j l q.2
      rcases mem_solderUnion_cases i j q.1 with ⟨a, ha⟩ | ⟨b, hb⟩
      · rw [solderProj_of_left projC projD _ ha]
        have him' : i.1 a = (solderUnion j l).1 m' := ha.trans (hml.trans hm'.symm)
        have hw := w.2 (a, m') ((mem_locationsSet i (solderUnion j l) (a, m')).mpr him')
        rw [solderProj_of_right projD projE w.1.2 hm'.symm] at hw
        have h1 : HEq (ha ▸ projC w.1.1 a) (projC w.1.1 a) := rec_heq (projC w.1.1 a) ha
        have h1b : HEq (him' ▸ (hm'.symm ▸ projE w.1.2.1.2 q.2))
            (hm'.symm ▸ projE w.1.2.1.2 q.2) :=
          rec_heq (hm'.symm ▸ projE w.1.2.1.2 q.2) him'.symm
        have h2 : HEq (hm'.symm ▸ projE w.1.2.1.2 q.2) (projE w.1.2.1.2 q.2) :=
          rec_heq (projE w.1.2.1.2 q.2) hm'.symm
        have h3 : HEq (((mem_locationsSet (solderUnion i j) l q).mp hq) ▸ projE w.1.2.1.2 q.2)
            (projE w.1.2.1.2 q.2) := rec_heq (projE w.1.2.1.2 q.2) _
        exact eq_of_heq (h1.trans ((heq_of_eq hw).trans (h1b.trans (h2.trans h3.symm))))
      · rw [solderProj_of_right projC projD _ hb]
        have hleft := solderProj_of_left projD projE w.1.2 (hm'.trans (hml.symm.trans hb.symm)).symm
        have hright := solderProj_of_right projD projE w.1.2 hm'.symm
        have hlr := hleft.symm.trans hright
        have h1 : HEq (hb ▸ projD w.1.2.1.1 b) (projD w.1.2.1.1 b) := rec_heq (projD w.1.2.1.1 b) hb
        have h2 : HEq ((hm'.trans (hml.symm.trans hb.symm)).symm ▸ projD w.1.2.1.1 b)
            (projD w.1.2.1.1 b) := rec_heq (projD w.1.2.1.1 b) _
        have h3 : HEq (hm'.symm ▸ projE w.1.2.1.2 q.2) (projE w.1.2.1.2 q.2) :=
          rec_heq (projE w.1.2.1.2 q.2) hm'.symm
        have h4 : HEq (((mem_locationsSet (solderUnion i j) l q).mp hq) ▸ projE w.1.2.1.2 q.2)
            (projE w.1.2.1.2 q.2) := rec_heq (projE w.1.2.1.2 q.2) _
        exact eq_of_heq (h1.trans (h2.symm.trans ((heq_of_eq hlr).trans (h3.trans h4.symm))))⟩
  left_inv w := by
    apply SolderBundle.ext
    · apply SolderBundle.ext <;> rfl
    · rfl
  right_inv w := by
    apply SolderBundle.ext
    · rfl
    · apply SolderBundle.ext <;> rfl

end Associativity

/-! ### Total soldered bundle `\bigsolder_{i \in \mathcal{I}} P_i` -/

section TotalSoldered

variable {N : ℕ} (U : Fin N → Type*) (P : TotalMultiIndex N → Type*)
  (projP : ∀ idx : TotalMultiIndex N, P idx → ∀ k : Fin idx.1.1, U (idx.2.1 k))

/-- The `2^N - 1`-fold soldered total port space
`\bigsolder^{\mathrm{lex}}_{i \in \mathcal{I}} P_i`, consisting of `TotalMultiIndex N`-indexed
families `(p_i)_{i \in \mathcal{I}}` whose projections agree on all overlapping factor indices
`L_{i,j}`. -/
def TotalSolderedBundle : Type _ :=
  { w : ∀ idx : TotalMultiIndex N, P idx //
      ∀ (idx₁ idx₂ : TotalMultiIndex N) (q : Fin idx₁.1.1 × Fin idx₂.1.1)
        (hq : q ∈ locationsSet idx₁.2 idx₂.2),
        projP idx₁ (w idx₁) q.1 =
          ((mem_locationsSet idx₁.2 idx₂.2 q).mp hq) ▸ projP idx₂ (w idx₂) q.2 }

/-- Extensionality for `TotalSolderedBundle`. -/
@[ext]
theorem TotalSolderedBundle.ext {w₁ w₂ : TotalSolderedBundle U P projP}
    (h : ∀ idx, w₁.1 idx = w₂.1 idx) : w₁ = w₂ :=
  Subtype.ext (funext h)

/-- **Total soldered bundle equivalence**: for `1 ≤ N` (`[NeZero N]`), the `2^N - 1`-fold
soldered bundle `\bigsolder_{i \in \mathcal{I}} P_i` is canonically equivalent to the bundle over
`\prod_{n=1}^N U_n` whose fiber over `u` assigns to each `i \in \mathcal{I}` an element of the
fiber of `P_i` over `(u_{i_1}, \dots, u_{i_r})`. -/
def totalSolderedBundleEquiv [NeZero N] :
    TotalSolderedBundle U P projP ≃
      Σ u : ∀ n : Fin N, U n,
        ∀ idx : TotalMultiIndex N, { p : P idx // projP idx p = fun k ↦ u (idx.2.1 k) } where
  toFun w :=
    ⟨fun n ↦ projP (singletonMultiIndex n) (w.1 (singletonMultiIndex n)) ⟨0, Nat.zero_lt_one⟩,
     fun idx ↦ ⟨w.1 idx, funext fun k ↦
       w.2 idx (singletonMultiIndex (idx.2.1 k)) (k, ⟨0, Nat.zero_lt_one⟩)
         ((mem_locationsSet idx.2 (singletonMultiIndex (idx.2.1 k)).2
           (k, ⟨0, Nat.zero_lt_one⟩)).mpr rfl)⟩⟩
  invFun s :=
    ⟨fun idx ↦ (s.2 idx).1, fun idx₁ idx₂ q hq ↦ by
      rw [(s.2 idx₁).2, (s.2 idx₂).2]
      have hij : idx₁.2.1 q.1 = idx₂.2.1 q.2 := (mem_locationsSet idx₁.2 idx₂.2 q).mp hq
      have h1 : HEq (hij ▸ s.1 (idx₂.2.1 q.2)) (s.1 (idx₂.2.1 q.2)) :=
        rec_heq (s.1 (idx₂.2.1 q.2)) hij.symm
      have hu : HEq (s.1 (idx₁.2.1 q.1)) (s.1 (idx₂.2.1 q.2)) := by rw [hij]
      exact eq_of_heq (hu.trans h1.symm)⟩
  left_inv w := by
    apply TotalSolderedBundle.ext
    intro idx
    rfl
  right_inv s := by
    rcases s with ⟨u, f⟩
    have heq_u : (fun n ↦ projP (singletonMultiIndex n)
        (f (singletonMultiIndex n)).1 ⟨0, Nat.zero_lt_one⟩) = u :=
      funext fun n ↦ congrFun (f (singletonMultiIndex n)).2 ⟨0, Nat.zero_lt_one⟩
    refine Sigma.ext heq_u (Function.hfunext rfl fun idx₁ idx₂ hidx ↦ ?_)
    subst hidx
    exact (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; simp_rw [congrFun heq_u])).mpr rfl

end TotalSoldered

end Papers.arxiv_2607_20740
