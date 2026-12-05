module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Hamidreza Amini Khorasgani,
Hemanta K. Maji, and Hai H. Nguyen, "Solving polynomial inequalities over spaces of convex sets and
applications", arXiv:2608.07794 (v1), https://arxiv.org/abs/2608.07794v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_07794.SetAlgebra
public import Papers.arxiv_2608_07794.WitnessTrees

/-!
# Reduction of Grid Lamination Fibers to Systems of Convex Set Inequalities

Formalizes Subsection 3.3 of `arXiv:2608.07794v1`:

1. **Convexity of lamination hull fibers**: for $0 < k$, every fiber
   $G_\Lambda^{(\infty)}(S)_w = \pi^{-1}(w) \cap G_\Lambda^{(\infty)}(S)$ is convex
   (`Lamination.Decomp.convex_fiberAt_hull`).
2. **Grid-fiber inequality system $I_{\mathcal{G}, S}$**: uniqueness of barycentric weights on
   affinely independent subsets (`Lamination.unique_barycentric_weights`), finiteness and explicit
   construction of the formal convex-set inequality system `Lamination.Decomp.gridFiberSystem` with
   singleton seed assignment `Lamination.seedParamAssign`.
3. **Reduction theorem**: for $0 < k$ (matching the standing assumption $0 \in \Lambda$ of
   `\label{def:G}`) and any sufficiently fine grid $\mathcal{G}$ for a finite seed set $S$, the
   lamination hull fibers $G_\Lambda^{(\infty)}(S)_w$ ($w \in \mathcal{G}$) coincide componentwise
   with the smallest solution $\mathrm{ss}(I_{\mathcal{G}, S}; \mathbf{P})$
   (`Lamination.Decomp.fiberAt_hull_eq_smallestSol_gridFiberSystem`,
   `Lamination.Decomp.fiberAt_hull_eq_smallestSol_of_isSufficientlyFineGrid`).

## Main declarations

- `Lamination.Decomp.convex_fiberAt_hull`, `Lamination.Decomp.replaceCoord`,
  `Lamination.Decomp.gridFinset`, `Lamination.unique_barycentric_weights`,
  `Lamination.existsUnique_barycentric_weights`.
- `Lamination.seedParamAssign`, `Lamination.Decomp.IsValidGridSimplex`,
  `Lamination.Decomp.gridFiberSystem`.
- `Lamination.Decomp.smallestSol_gridFiberSystem_subset_fiberAt_hull`,
  `Lamination.Decomp.fiberAt_hull_subset_smallestSol_gridFiberSystem`,
  `Lamination.Decomp.fiberAt_hull_eq_smallestSol_gridFiberSystem`,
  `Lamination.Decomp.fiberAt_hull_eq_smallestSol_of_isSufficientlyFineGrid`.

## Source correspondence

- `def:cI`, `eqn:I.1`, `eqn:I.1`--`eqn:I.2`, and following Remark (`arxiv-laminar.tex`,
  lines 255–308): `Lamination.unique_barycentric_weights`,
  `Lamination.existsUnique_barycentric_weights`, `Lamination.seedParamAssign`,
  `Lamination.Decomp.IsValidGridSimplex`, `Lamination.Decomp.gridFiberSystem`.
- `prop:reduction-lam-system` (`arxiv-laminar.tex`, lines 311–317 & 575–990):
  `Lamination.Decomp.convex_fiberAt_hull`,
  `Lamination.Decomp.smallestSol_gridFiberSystem_subset_fiberAt_hull`,
  `Lamination.Decomp.fiberAt_hull_subset_smallestSol_gridFiberSystem`,
  `Lamination.Decomp.fiberAt_hull_eq_smallestSol_gridFiberSystem`,
  `Lamination.Decomp.fiberAt_hull_eq_smallestSol_of_isSufficientlyFineGrid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07794
open Set
open scoped Pointwise

namespace Lamination

/-! ### 1. Convexity of lamination hull fibers and barycentric uniqueness -/

section FiberAndGridHelpers
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- Every fiber $G_\Lambda^{(\infty)}(S)_w$ of the lamination hull over $w \in V$ is convex when
$0 < k$. -/
theorem Decomp.convex_fiberAt_hull (D : Decomp V k) (hk : 0 < k) (S : Set V) (w : V) :
    Convex ℝ (D.fiberAt (hull D.admissibleDirs S) w) := by
  rintro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · have ha1 : a = 1 := by linarith
      simpa [ha1] using hx
    · obtain ⟨hxw, hxH⟩ := D.mem_fiberAt_iff.mp hx
      obtain ⟨hyw, hyH⟩ := D.mem_fiberAt_iff.mp hy
      have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
      have ha1 : a < 1 := by linarith
      refine D.mem_fiberAt_iff.mpr ⟨?_, ?_⟩
      · rw [map_add, map_smul, map_smul, hxw, hyw, ← add_smul, hab, one_smul]
      · rw [hb_eq]
        exact step_hull_subset_hull (D.zero_mem_admissibleDirs hk) S
          (mem_step_iff.mpr ⟨x, hxH, y, hyH,
            D.U_subset_admissibleDirs hk ((D.sub_mem_U_iff x y).mpr (hxw.trans hyw.symm)),
            a, hapos, ha1, rfl⟩)

/-- Replaces the $i$-th $W_i$-coordinate of $w \in V$ with $a \in V$, yielding
$w - \pi_i(w) + a$. -/
noncomputable def Decomp.replaceCoord (D : Decomp V k) (i : Fin k) (w a : V) : V :=
  w - D.projW i w + a

theorem Decomp.replaceCoord_def (D : Decomp V k) (i : Fin k) (w a : V) :
    D.replaceCoord i w a = w - D.projW i w + a := by rfl

@[simp, grind =] theorem Decomp.replaceCoord_self (D : Decomp V k) (i : Fin k) (w : V) :
    D.replaceCoord i w (D.projW i w) = w :=
  sub_add_cancel w (D.projW i w)

theorem Decomp.replaceCoord_injective (D : Decomp V k) (i : Fin k) (w : V) :
    Function.Injective (D.replaceCoord i w) := fun _ _ h ↦ add_left_cancel h

@[simp] theorem Decomp.projW_replaceCoord_self (D : Decomp V k) (i : Fin k) (w : V) {a : V}
    (ha : a ∈ D.W i) : D.projW i (D.replaceCoord i w a) = a := by
  rw [replaceCoord_def, map_add, map_sub, D.projW_idem, sub_self, zero_add, D.projW_of_mem_W ha]

theorem Decomp.projW_replaceCoord_of_ne (D : Decomp V k) {i j : Fin k} (hij : j ≠ i) (w : V)
    {a : V} (ha : a ∈ D.W i) : D.projW j (D.replaceCoord i w a) = D.projW j w := by
  rw [replaceCoord_def, map_add, map_sub, D.projW_comp_ne hij, sub_zero,
    D.projW_of_mem_W_ne hij.symm ha, add_zero]

theorem Decomp.replaceCoord_mem_gridSet (D : Decomp V k) {G : Fin k → Set V}
    (hGW : ∀ j, G j ⊆ D.W j) {i : Fin k} {w a : V} (hw : w ∈ D.gridSet G) (ha : a ∈ G i) :
    D.replaceCoord i w a ∈ D.gridSet G := by
  obtain ⟨hwW, hwg⟩ := D.mem_gridSet_iff.mp hw
  have haW : a ∈ D.W i := hGW i ha
  refine D.mem_gridSet_iff.mpr ⟨?_, fun j ↦ ?_⟩
  · exact Submodule.add_mem _
      (Submodule.sub_mem _ hwW (Submodule.mem_iSup_of_mem i (D.projW_mem_W i w)))
      (Submodule.mem_iSup_of_mem i haW)
  · by_cases hij : j = i
    · subst hij; rwa [D.projW_replaceCoord_self j w haW]
    · rw [D.projW_replaceCoord_of_ne hij w haW]; exact hwg j

/-- Explicit finite Cartesian grid `Finset V` constructed from finite coordinate slices
`Gi : Fin k → Finset V`. -/
noncomputable def Decomp.gridFinset (D : Decomp V k) (Gi : Fin k → Finset V) : Finset V := by
  classical
  let _ := D
  exact (Fintype.piFinset Gi).image fun g ↦ ∑ i : Fin k, g i

theorem Decomp.coe_gridFinset (D : Decomp V k) {Gi : Fin k → Finset V}
    (hGW : ∀ i, (Gi i : Set V) ⊆ D.W i) :
    (D.gridFinset Gi : Set V) = D.gridSet (fun i ↦ (Gi i : Set V)) := by
  classical
  ext w
  simp only [gridFinset, Finset.coe_image, Finset.mem_coe, Fintype.mem_piFinset, mem_image,
    D.mem_gridSet_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (hGW i (hg i)), fun i ↦ ?_⟩
    rw [map_sum, Finset.sum_eq_single i]
    · rw [D.projW_of_mem_W (hGW i (hg i))]; exact hg i
    · intro j _ hji; exact D.projW_of_mem_W_ne hji (hGW j (hg j))
    · intro hni; exact (hni (Finset.mem_univ i)).elim
  · rintro ⟨hwW, hwg⟩
    exact ⟨fun i ↦ D.projW i w, hwg, (D.projTotal_apply w).symm.trans (D.projTotal_of_mem_W hwW)⟩

/-- Uniqueness of barycentric weights on an affinely independent finite subset `σ : Finset V`. -/
theorem unique_barycentric_weights {σ : Finset V}
    (haff : AffineIndependent ℝ (fun a : σ ↦ (a.1 : V))) {w₀ : V} {α₁ α₂ : V → ℝ}
    (hsum₁ : ∑ a ∈ σ, α₁ a = 1) (hcomb₁ : ∑ a ∈ σ, α₁ a • a = w₀)
    (hsum₂ : ∑ a ∈ σ, α₂ a = 1) (hcomb₂ : ∑ a ∈ σ, α₂ a • a = w₀) :
    ∀ a ∈ σ, α₁ a = α₂ a := by
  intro a ha
  have h1 : ∑ x : σ, α₁ x.1 = ∑ x : σ, α₂ x.1 := by
    rw [Finset.sum_coe_sort σ α₁, Finset.sum_coe_sort σ α₂, hsum₁, hsum₂]
  have hv : ∑ x : σ, α₁ x.1 • (x.1 : V) = ∑ x : σ, α₂ x.1 • (x.1 : V) := by
    rw [Finset.sum_coe_sort σ (fun x ↦ α₁ x • x), Finset.sum_coe_sort σ (fun x ↦ α₂ x • x),
      hcomb₁, hcomb₂]
  exact haff.eq_of_sum_eq_sum h1 hv ⟨a, ha⟩ (Finset.mem_univ _)

/-- Existence and uniqueness of strictly positive barycentric weights supported on an affinely
independent finite subset `σ : Finset V`. -/
theorem existsUnique_barycentric_weights {σ : Finset V}
    (haff : AffineIndependent ℝ (fun a : σ ↦ (a.1 : V))) {w₀ : V}
    (hex : ∃ α : ↥σ → ℝ, (∀ a, 0 < α a) ∧ ∑ a, α a = 1 ∧ ∑ a, α a • (a.1 : V) = w₀) :
    ∃! α : ↥σ → ℝ, (∀ a, 0 < α a) ∧ ∑ a, α a = 1 ∧ ∑ a, α a • (a.1 : V) = w₀ := by
  obtain ⟨α, hpos, hsum, hcomb⟩ := hex
  refine ⟨α, ⟨hpos, hsum, hcomb⟩, fun β ⟨_, hβsum, hβcomb⟩ ↦ ?_⟩
  ext a
  exact haff.eq_of_sum_eq_sum (hβsum.trans hsum.symm) (hβcomb.trans hcomb.symm) a
    (Finset.mem_univ a)

end FiberAndGridHelpers

/-! ### 2. Construction of the grid-fiber inequality system $I_{\mathcal{G}, S}$ -/

section GridFiberSystem

/-- Parameter assignment $\mathbf{P}(P_v) = \{v\}$ mapping each seed point $v \in SF$ to its
singleton subset in `V`. -/
def seedParamAssign {V : Type*} (SF : Finset V) : ↥SF → Set V :=
  fun v ↦ {(v : V)}

theorem seedParamAssign_def {V : Type*} (SF : Finset V) :
    seedParamAssign SF = fun v : ↥SF ↦ {(v : V)} := by rfl

@[simp, grind =] theorem seedParamAssign_apply {V : Type*} (SF : Finset V) (v : ↥SF) :
    seedParamAssign SF v = {(v : V)} := by rfl

section SystemConstruction
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- Predicate characterizing valid affinely independent grid simplices $\sigma \subseteq W_i$
of cardinality $2 \le |\sigma| \le \dim W_i + 1$ whose positive convex combinations represent
$\pi_i(w)$ and whose slice shifts $w - \pi_i(w) + a$ lie in `GF`. -/
def Decomp.IsValidGridSimplex [FiniteDimensional ℝ V] (D : Decomp V k) (GF : Finset V) (i : Fin k)
    (w : ↥GF) (σ : Finset V) : Prop :=
  (∀ a ∈ σ, a ∈ D.W i) ∧
  2 ≤ σ.card ∧
  σ.card ≤ Fintype.card (Module.Free.ChooseBasisIndex ℝ (D.W i)) + 1 ∧
  AffineIndependent ℝ (fun a : σ ↦ (a.1 : V)) ∧
  (∀ a ∈ σ, D.replaceCoord i w.1 a ∈ GF) ∧
  ∃ α : V → ℝ, (∀ a ∈ σ, 0 < α a) ∧ ∑ a ∈ σ, α a = 1 ∧ ∑ a ∈ σ, α a • a = D.projW i w.1

variable [FiniteDimensional ℝ V]

theorem Decomp.isValidGridSimplex_def (D : Decomp V k) (GF : Finset V) (i : Fin k) (w : ↥GF)
    (σ : Finset V) :
    D.IsValidGridSimplex GF i w σ =
      ((∀ a ∈ σ, a ∈ D.W i) ∧
       2 ≤ σ.card ∧
       σ.card ≤ Module.finrank ℝ (D.W i) + 1 ∧
       AffineIndependent ℝ (fun a : σ ↦ (a.1 : V)) ∧
       (∀ a ∈ σ, D.replaceCoord i w.1 a ∈ GF) ∧
       ∃ α : V → ℝ, (∀ a ∈ σ, 0 < α a) ∧ ∑ a ∈ σ, α a = 1 ∧
         ∑ a ∈ σ, α a • a = D.projW i w.1) := by
  rw [Decomp.IsValidGridSimplex, ← Module.finrank_eq_card_chooseBasisIndex ℝ (D.W i)]

private noncomputable def baryWeightsOfValid {D : Decomp V k} {GF : Finset V} {i : Fin k}
    {w : ↥GF} {σ : Finset V} (hσ : D.IsValidGridSimplex GF i w σ) : V → ℝ :=
  Classical.choose hσ.2.2.2.2.2

private lemma baryWeightsOfValid_spec {D : Decomp V k} {GF : Finset V} {i : Fin k}
    {w : ↥GF} {σ : Finset V} (hσ : D.IsValidGridSimplex GF i w σ) :
    (∀ a ∈ σ, 0 < baryWeightsOfValid hσ a) ∧
      ∑ a ∈ σ, baryWeightsOfValid hσ a = 1 ∧
      ∑ a ∈ σ, baryWeightsOfValid hσ a • a = D.projW i w.1 :=
  Classical.choose_spec hσ.2.2.2.2.2

private noncomputable def shiftGridEmb {D : Decomp V k} {GF : Finset V} {i : Fin k}
    {w : ↥GF} {σ : Finset V} (hσ : D.IsValidGridSimplex GF i w σ) : ↥σ ↪ ↥GF where
  toFun a := ⟨D.replaceCoord i w.1 a.1, hσ.2.2.2.2.1 a.1 a.2⟩
  inj' _ _ h := Subtype.ext (D.replaceCoord_injective i w.1 (congrArg Subtype.val h))

private noncomputable def type2FormalCL {D : Decomp V k} {GF : Finset V} (SF : Finset V)
    {i : Fin k} {w : ↥GF} {σ : Finset V} (hσ : D.IsValidGridSimplex GF i w σ) :
    Convex.FormalCL ↥GF ↥SF where
  coeff
    | .inl u => by
      classical
      exact if h : ∃ a : ↥σ, shiftGridEmb hσ a = u then baryWeightsOfValid hσ h.choose.1 else 0
    | .inr _ => 0
  coeff_nonneg
    | .inl u => by
      classical
      dsimp only
      split_ifs with h
      · exact ((baryWeightsOfValid_spec hσ).1 h.choose.1 h.choose.2).le
      · exact le_rfl
    | .inr _ => le_rfl
  sum_coeff := by
    classical
    rw [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
    have hmap : ∑ u : ↥GF,
        (if h : ∃ a : ↥σ, shiftGridEmb hσ a = u then baryWeightsOfValid hσ h.choose.1 else 0) =
        ∑ a : ↥σ, baryWeightsOfValid hσ a.1 := by
      refine (Fintype.sum_of_injective (shiftGridEmb hσ) (shiftGridEmb hσ).injective
        (fun a : ↥σ ↦ baryWeightsOfValid hσ a.1)
        (fun u : ↥GF ↦ if h : ∃ a : ↥σ, shiftGridEmb hσ a = u then
          baryWeightsOfValid hσ h.choose.1 else 0)
        (fun u hu ↦ dite_eq_right hu) (fun a ↦ ?_)).symm
      have hex : ∃ b : ↥σ, shiftGridEmb hσ b = shiftGridEmb hσ a := ⟨a, rfl⟩
      rw [dite_eq_left hex, (shiftGridEmb hσ).injective hex.choose_spec]
    rw [hmap, Finset.sum_coe_sort σ (baryWeightsOfValid hσ)]
    exact (baryWeightsOfValid_spec hσ).2.1

private lemma coeff_type2FormalCL_inl_apply {D : Decomp V k} {GF : Finset V} (SF : Finset V)
    {i : Fin k} {w : ↥GF} {σ : Finset V} (hσ : D.IsValidGridSimplex GF i w σ) (a : ↥σ) :
    (type2FormalCL SF hσ).coeff (.inl (shiftGridEmb hσ a)) = baryWeightsOfValid hσ a.1 := by
  classical
  change (if h : ∃ b : ↥σ, shiftGridEmb hσ b = shiftGridEmb hσ a then
      baryWeightsOfValid hσ h.choose.1 else 0) = baryWeightsOfValid hσ a.1
  have hex : ∃ b : ↥σ, shiftGridEmb hσ b = shiftGridEmb hσ a := ⟨a, rfl⟩
  rw [dite_eq_left hex, (shiftGridEmb hσ).injective hex.choose_spec]

private lemma coeff_type2FormalCL_inl_of_not_exists {D : Decomp V k} {GF : Finset V}
    (SF : Finset V) {i : Fin k} {w : ↥GF} {σ : Finset V} (hσ : D.IsValidGridSimplex GF i w σ)
    {u : ↥GF} (hu : ¬∃ a : ↥σ, shiftGridEmb hσ a = u) :
    (type2FormalCL SF hσ).coeff (.inl u) = 0 := by
  classical
  change (if h : ∃ b : ↥σ, shiftGridEmb hσ b = u then baryWeightsOfValid hσ h.choose.1 else 0) = 0
  exact dite_eq_right hu

private lemma evalCL_type2FormalCL {D : Decomp V k} {GF SF : Finset V} {i : Fin k}
    {w : ↥GF} {σ : Finset V} (hσ : D.IsValidGridSimplex GF i w σ)
    (X : ↥GF → Set V) (P : ↥SF → Set V) :
    Convex.evalCL (type2FormalCL SF hσ) X P =
      ∑ a ∈ σ.attach, baryWeightsOfValid hσ a.1 • X (shiftGridEmb hσ a) := by
  classical
  rw [Convex.evalCL_def]
  have hparam_empty : Finset.univ.filter
      (fun p : ↥SF ↦ 0 < (type2FormalCL SF hσ).coeff (.inr p)) = ∅ := by
    ext p; simp [type2FormalCL]
  rw [hparam_empty, Finset.sum_empty, add_zero]
  have hflt : Finset.univ.filter (fun u : ↥GF ↦ 0 < (type2FormalCL SF hσ).coeff (.inl u)) =
      σ.attach.map (shiftGridEmb hσ) := by
    ext u
    rw [Finset.mem_filter, Finset.mem_map]
    simp only [Finset.mem_univ, true_and, Finset.mem_attach]
    constructor
    · intro hpos
      by_cases hex : ∃ a : ↥σ, shiftGridEmb hσ a = u
      · obtain ⟨a, rfl⟩ := hex; exact ⟨a, rfl⟩
      · rw [coeff_type2FormalCL_inl_of_not_exists SF hσ hex] at hpos
        exact (lt_irrefl 0 hpos).elim
    · rintro ⟨a, rfl⟩
      rw [coeff_type2FormalCL_inl_apply]
      exact (baryWeightsOfValid_spec hσ).1 a.1 a.2
  rw [hflt, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [coeff_type2FormalCL_inl_apply]

private noncomputable def type1SetPoly (D : Decomp V k) (GF SF : Finset V) (w : ↥GF) :
    Convex.SetPoly ↥GF ↥SF := by
  classical
  exact Convex.SetPoly.finsetCplus (Finset.univ.filter fun v : ↥SF ↦ D.projTotal v.1 = w.1)
    fun v ↦ Convex.SetPoly.ofCL (Convex.FormalCL.ofParam v)

private noncomputable def type2SetPoly (D : Decomp V k) (GF SF : Finset V) (w : ↥GF) :
    Convex.SetPoly ↥GF ↥SF := by
  classical
  exact Convex.SetPoly.finsetCplus Finset.univ fun i : Fin k ↦
    let valid := ((GF.image (D.projW i)).powerset.filter fun σ ↦ D.IsValidGridSimplex GF i w σ)
    Convex.SetPoly.finsetCplus valid.attach fun σ ↦
      Convex.SetPoly.ofCL (type2FormalCL SF (Finset.mem_filter.mp σ.2).2)

/-- The finite formal inequality system $I_{\mathcal{G}, S}$ (`def:cI`) over variables indexed by
`GF` and parameters indexed by `SF`, combining seed inequalities $X_{\pi(v)} \ge P_v$ (`eqn:I.1`)
and affinely independent grid-simplex inequalities (`eqn:I.2`). -/
noncomputable def Decomp.gridFiberSystem (D : Decomp V k) (GF SF : Finset V) :
    Convex.IneqSystem ↥GF ↥SF :=
  fun w ↦ (type1SetPoly D GF SF w).cplus (type2SetPoly D GF SF w)

private lemma evalPoly_gridFiberSystem (D : Decomp V k) (GF SF : Finset V) (w : ↥GF)
    (X : ↥GF → Set V) (P : ↥SF → Set V) :
    Convex.evalPoly (D.gridFiberSystem GF SF w) X P =
      (⋃ (v : ↥SF) (_ : D.projTotal v.1 = w.1), P v) ∪
        ⋃ (i : Fin k) (σ : Finset V) (hσ : D.IsValidGridSimplex GF i w σ),
          ∑ a ∈ σ.attach, baryWeightsOfValid hσ a.1 • X (shiftGridEmb hσ a) := by
  classical
  unfold Decomp.gridFiberSystem type1SetPoly type2SetPoly
  rw [Convex.evalPoly_cplus]
  congr 1
  · rw [Convex.evalPoly_finsetCplus]
    ext z; simp
  · rw [Convex.evalPoly_finsetCplus]
    ext z
    simp only [mem_iUnion, Finset.mem_univ, exists_true_left, Convex.evalPoly_finsetCplus,
      Finset.mem_attach, Convex.evalPoly_ofCL, evalCL_type2FormalCL, Subtype.exists]
    refine exists_congr fun i ↦ exists_congr fun σ ↦ ⟨?_, ?_⟩
    · rintro ⟨hmem, hz⟩
      exact ⟨(Finset.mem_filter.mp hmem).2, hz⟩
    · rintro ⟨hσ, hz⟩
      have hsub : σ ∈ (GF.image (D.projW i)).powerset := by
        rw [Finset.mem_powerset]
        intro a ha
        exact Finset.mem_image.mpr
          ⟨D.replaceCoord i w.1 a, hσ.2.2.2.2.1 a ha,
            D.projW_replaceCoord_self i w.1 (hσ.1 a ha)⟩
      exact ⟨Finset.mem_filter.mpr ⟨hsub, hσ⟩, hz⟩

end SystemConstruction
end GridFiberSystem

/-! ### 3. Equality of hull fibers and smallest solution of $I_{\mathcal{G}, S}$ -/

section ReductionProof
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

private lemma sum_smul_mem_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → V)
    (A : ι → Set V) (hu : ∀ j ∈ s, u j ∈ A j) :
    ∑ j ∈ s, c j • u j ∈ ∑ j ∈ s, c j • A j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact Set.add_mem_add (Set.smul_mem_smul_set (hu j (Finset.mem_insert_self j s)))
      (ih fun l hl ↦ hu l (Finset.mem_insert_of_mem hl))

private lemma exists_of_mem_sum_smul {ι : Type*} {s : Finset ι} {c : ι → ℝ} {A : ι → Set V}
    {z : V} (hz : z ∈ ∑ j ∈ s, c j • A j) :
    ∃ u : ι → V, (∀ j ∈ s, u j ∈ A j) ∧ ∑ j ∈ s, c j • u j = z := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    rw [Finset.sum_empty] at hz
    rcases mem_singleton_iff.mp hz with rfl
    exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj] at hz
    rcases Set.mem_add.mp hz with ⟨_, ⟨y, hy, rfl⟩, z', hz', rfl⟩
    obtain ⟨u, hu, rfl⟩ := ih hz'
    refine ⟨Function.update u j y, fun l hl ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hl with rfl | hls
      · simpa using hy
      · simpa [Function.update_of_ne (fun h : l = j ↦ hj (h ▸ hls))] using hu l hls
    · rw [Finset.sum_insert hj, Function.update_self]
      exact congrArg (c j • y + ·) (Finset.sum_congr rfl fun l hl ↦ by
        rw [Function.update_of_ne (fun h : l = j ↦ hj (h ▸ hl))])

variable [FiniteDimensional ℝ V]

/-- The lamination hull fiber tuple $(G_\Lambda^{(\infty)}(S)_w)_{w \in GF}$ is a solution of
`D.gridFiberSystem GF SF` whenever $0 < k$ and $(SF : \mathrm{Set}\,V) \subseteq S$. -/
theorem Decomp.fiberAt_hull_mem_solutions_gridFiberSystem (D : Decomp V k) (hk : 0 < k)
    {S : Set V} {GF SF : Finset V} (hSF : (SF : Set V) ⊆ S) :
    (fun w : ↥GF ↦
      (⟨D.fiberAt (hull D.admissibleDirs S) w.1, D.convex_fiberAt_hull hk S w.1⟩ :
        Convex.ConvexSubset V)) ∈
      Convex.solutions (D.gridFiberSystem GF SF) (seedParamAssign SF) := by
  rw [Convex.mem_solutions_iff, Convex.isSolution_iff]
  intro w z hz
  simp only [Convex.ConvexSubset.coe_mk] at hz ⊢
  rw [evalPoly_gridFiberSystem] at hz
  rcases hz with hz1 | hz2
  · simp only [mem_iUnion, seedParamAssign_apply, mem_singleton_iff] at hz1
    obtain ⟨v, hvw, rfl⟩ := hz1
    exact D.mem_fiberAt_iff.mpr ⟨hvw, subset_hull D.admissibleDirs S (hSF v.2)⟩
  · simp only [mem_iUnion] at hz2
    obtain ⟨i, σ, hσ, hzsum⟩ := hz2
    obtain ⟨u, hu, rfl⟩ := exists_of_mem_sum_smul hzsum
    obtain ⟨hpos, hsum1, hcomb⟩ := baryWeightsOfValid_spec hσ
    have haW : ∀ a : ↥σ, a.1 ∈ D.W i := fun a ↦ hσ.1 a.1 a.2
    have hu_proj : ∀ a : ↥σ, D.projTotal (u a) = D.replaceCoord i w.1 a.1 := fun a ↦
      (D.mem_fiberAt_iff.mp (hu a (Finset.mem_attach _ a))).1
    have hu_hull : ∀ a : ↥σ, u a ∈ hull D.admissibleDirs S := fun a ↦
      (D.mem_fiberAt_iff.mp (hu a (Finset.mem_attach _ a))).2
    refine D.mem_fiberAt_iff.mpr ⟨?_, ?_⟩
    · rw [map_sum]
      simp_rw [map_smul, hu_proj, Decomp.replaceCoord_def, smul_add, Finset.sum_add_distrib,
        ← Finset.sum_smul]
      have h1 : ∑ a ∈ σ.attach, baryWeightsOfValid hσ a.1 = 1 :=
        (Finset.sum_attach σ (baryWeightsOfValid hσ)).trans hsum1
      have h2 : ∑ a ∈ σ.attach, baryWeightsOfValid hσ a.1 • a.1 = D.projW i w.1 :=
        (Finset.sum_attach σ (fun a ↦ baryWeightsOfValid hσ a • a)).trans hcomb
      rw [h1, one_smul, h2, sub_add_cancel]
    · refine convexComb_mem_hull_of_sub_mem_submodule (Λ := D.admissibleDirs)
        (H := D.U ⊔ D.W i) (fun x hx ↦ D.mem_admissibleDirs_iff.mpr ⟨i, hx⟩)
        σ.attach u (fun a ↦ baryWeightsOfValid hσ a.1)
        (fun a _ ↦ hu_hull a) (fun a _ b _ ↦ ?_)
        (fun a _ ↦ (hpos a.1 a.2).le)
        ((Finset.sum_attach σ (baryWeightsOfValid hσ)).trans hsum1)
      rw [D.sub_mem_U_sup_W_iff]
      intro j hj
      calc D.projW j (u a) = D.projW j (D.projTotal (u a)) := (D.projW_projTotal j (u a)).symm
        _ = D.projW j (D.replaceCoord i w.1 a.1) := by rw [hu_proj a]
        _ = D.projW j w.1 := D.projW_replaceCoord_of_ne hj w.1 (haW a)
        _ = D.projW j (D.replaceCoord i w.1 b.1) :=
            (D.projW_replaceCoord_of_ne hj w.1 (haW b)).symm
        _ = D.projW j (D.projTotal (u b)) := by rw [hu_proj b]
        _ = D.projW j (u b) := D.projW_projTotal j (u b)

/-- For $0 < k$ and $(SF : \mathrm{Set}\,V) \subseteq S$, the smallest solution of
`D.gridFiberSystem GF SF` is contained in $G_\Lambda^{(\infty)}(S)_w$ at every $w \in GF$. -/
theorem Decomp.smallestSol_gridFiberSystem_subset_fiberAt_hull (D : Decomp V k) (hk : 0 < k)
    {S : Set V} {GF SF : Finset V} (hSF : (SF : Set V) ⊆ S) (w : ↥GF) :
    (Convex.smallestSol (D.gridFiberSystem GF SF) (seedParamAssign SF) w : Set V) ⊆
      D.fiberAt (hull D.admissibleDirs S) (w : V) :=
  Convex.smallestSol_le (D.fiberAt_hull_mem_solutions_gridFiberSystem hk hSF) w

private lemma griddedWitnessTree_val_mem_itrFromEmpty (D : Decomp V k)
    {G : Fin k → Set V} {S : Set V} (hGW : ∀ i, G i ⊆ D.W i)
    {GF SF : Finset V} (hGF : (GF : Set V) = D.gridSet G) (hSF : (SF : Set V) = S) :
    ∀ (t : ℕ) (w : ↥GF) (T : WitnessTree V k),
      T.height ≤ t → D.IsWitnessTree S T → D.IsGridded G [] T → D.projTotal T.val = w.1 →
        T.val ∈
          (Convex.itrFromEmpty (t + 1) (D.gridFiberSystem GF SF) (seedParamAssign SF) w :
            Set V) := by
  classical
  intro t
  induction t with
  | zero =>
    intro w T hht hwit _ hproj
    cases T with
    | leaf v =>
      rw [WitnessTree.val_leaf] at hproj ⊢
      have hvS : v ∈ S := (D.isWitnessTree_leaf_iff S v).mp hwit
      have hvSF : v ∈ SF := by rwa [← Finset.mem_coe, hSF]
      rw [Convex.itrFromEmpty_def, Convex.itr_succ, Convex.itr_zero,
        Convex.coe_knasterTarskiOp_apply]
      refine subset_convexHull ℝ _ (Or.inr ?_)
      rw [evalPoly_gridFiberSystem]
      exact Or.inl (mem_iUnion₂.mpr ⟨⟨v, hvSF⟩, hproj, rfl⟩)
    | node v dir children =>
      obtain ⟨hne, -⟩ := (D.isWitnessTree_node_iff S v dir children).mp hwit
      cases hch : children with
      | nil => exact (hne hch).elim
      | cons hd tl =>
        have hlt := WitnessTree.child_height_lt (v := v) (d := dir) (hch ▸ List.mem_cons_self)
        omega
  | succ t ih =>
    intro w T hht hwit hgrid hproj
    cases T with
    | leaf v =>
      have h0 := ih w (.leaf v) (by simp) hwit hgrid hproj
      rw [Convex.itrFromEmpty_def] at h0 ⊢
      exact Convex.itr_le_succ (t + 1) (D.gridFiberSystem GF SF) ⊥ (seedParamAssign SF) w h0
    | node v i children =>
      rw [WitnessTree.val_node] at hproj ⊢
      obtain ⟨hne, hpos, hsum1, hcombo, hproj_ne, hch_wit⟩ :=
        (D.isWitnessTree_node_iff S v i children).mp hwit
      obtain ⟨-, hch_grid⟩ := (D.isGridded_nil_node_iff G v i children).mp hgrid
      let M := Fin children.length
      have hM_ne : (Finset.univ : Finset M).Nonempty := by
        have hlen : 0 < children.length := List.length_pos_of_ne_nil hne
        exact ⟨⟨0, hlen⟩, Finset.mem_univ _⟩
      let aWt (r : M) : ℝ := (children.get r).1
      let chTree (r : M) : WitnessTree V k := (children.get r).2
      let vPt (r : M) : V := (chTree r).val
      let yPt (r : M) : V := D.projW i (vPt r)
      have ha_pos (r : M) : 0 < aWt r := hpos _ (List.get_mem children r)
      have ha_sum : ∑ r : M, aWt r = 1 := by
        rw [← List.sum_ofFn]
        have hmap : List.ofFn aWt = children.map Prod.fst :=
          List.ext_getElem (by simp) fun m _ _ ↦ by simp [aWt]
        rw [hmap, hsum1]
      have hv_sum : ∑ r : M, aWt r • vPt r = v := by
        rw [← List.sum_ofFn]
        have hmap : List.ofFn (fun r : M ↦ aWt r • vPt r) =
            children.map (fun p ↦ p.1 • p.2.val) :=
          List.ext_getElem (by simp) fun m _ _ ↦ by simp [aWt, vPt, chTree]
        rw [hmap, hcombo]
      have hy_mem_Gi (r : M) : yPt r ∈ G i := by
        have hgr := hch_grid _ (List.get_mem children r)
        dsimp only [yPt, vPt]
        cases hc : chTree r with
        | leaf u =>
          exact ((D.isGridded_nil_leaf_iff G u).mp (hc ▸ hgr)) i (by simp)
        | node u d chs =>
          exact ((D.isGridded_nil_node_iff G u d chs).mp (hc ▸ hgr)).1 i (by simp)
      have hw_mem_G : w.1 ∈ D.gridSet G := by
        have hw' : w.1 ∈ (GF : Set V) := w.2; rwa [hGF] at hw'
      have hshift_GF (a : V) (haG : a ∈ G i) : D.replaceCoord i w.1 a ∈ GF := by
        rw [← Finset.mem_coe, hGF]
        exact D.replaceCoord_mem_gridSet hGW hw_mem_G haG
      have hv_proj (r : M) : D.projTotal (vPt r) = D.replaceCoord i w.1 (yPt r) := by
        refine D.eq_of_projW_eq_of_mem_W (D.projTotal_mem_W _)
          ((D.mem_gridSet_iff.mp (D.replaceCoord_mem_gridSet hGW hw_mem_G (hy_mem_Gi r))).1)
          fun j ↦ ?_
        rw [D.projW_projTotal]
        by_cases hij : j = i
        · subst hij
          exact (D.projW_replaceCoord_self j w.1 (hGW j (hy_mem_Gi r))).symm
        · rw [D.projW_replaceCoord_of_ne hij w.1 (hGW i (hy_mem_Gi r)),
            hproj_ne _ (List.get_mem children r) j hij, ← D.projW_projTotal j v, hproj]
      have hv_itr (r : M) : vPt r ∈
          (Convex.itrFromEmpty (t + 1) (D.gridFiberSystem GF SF) (seedParamAssign SF)
            ⟨D.replaceCoord i w.1 (yPt r), hshift_GF _ (hy_mem_Gi r)⟩ : Set V) := by
        have hlt : (chTree r).height < (WitnessTree.node v i children).height :=
          WitnessTree.child_height_lt (v := v) (d := i) (List.get_mem children r)
        exact ih ⟨D.replaceCoord i w.1 (yPt r), hshift_GF _ (hy_mem_Gi r)⟩ (chTree r)
          (by omega) (hch_wit _ (List.get_mem children r))
          (hch_grid _ (List.get_mem children r)) (hv_proj r)
      -- Compress equal `W_i`-coordinates onto `A = image yPt`.
      let A : Finset V := Finset.univ.image yPt
      have hA_Gi : ∀ a ∈ A, a ∈ G i := fun a ha ↦ by
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp ha; exact hy_mem_Gi r
      let fib (a : V) : Finset M := Finset.univ.filter fun r : M ↦ yPt r = a
      let lam (a : V) : ℝ := ∑ r ∈ fib a, aWt r
      have hlam_pos : ∀ a ∈ A, 0 < lam a := fun a ha ↦ by
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.sum_pos (fun s _ ↦ ha_pos s)
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
      have hlam_sum : ∑ a ∈ A, lam a = 1 :=
        (Finset.sum_fiberwise_of_maps_to (fun r _ ↦ Finset.mem_image_of_mem yPt (Finset.mem_univ r))
          aWt).trans ha_sum
      let uPt (a : V) : V := ∑ r ∈ fib a, (aWt r / lam a) • vPt r
      have hu_itr (a : V) (haA : a ∈ A) : uPt a ∈
          (Convex.itrFromEmpty (t + 1) (D.gridFiberSystem GF SF) (seedParamAssign SF)
            ⟨D.replaceCoord i w.1 a, hshift_GF a (hA_Gi a haA)⟩ : Set V) := by
        have hconv := (Convex.itrFromEmpty (t + 1) (D.gridFiberSystem GF SF) (seedParamAssign SF)
          ⟨D.replaceCoord i w.1 a, hshift_GF a (hA_Gi a haA)⟩).convex
        refine hconv.sum_mem (fun r _ ↦ div_nonneg (ha_pos r).le (hlam_pos a haA).le) ?_
          fun r hr ↦ ?_
        · simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          exact mul_inv_cancel₀ (hlam_pos a haA).ne'
        · have hyr : yPt r = a := (Finset.mem_filter.mp hr).2
          simpa [hyr] using hv_itr r
      have hv_eq_u : ∑ a ∈ A, lam a • uPt a = v := by
        have hmul (a : V) (haA : a ∈ A) : lam a • uPt a = ∑ r ∈ fib a, aWt r • vPt r := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by
            rw [smul_smul, mul_div_cancel₀ _ (hlam_pos a haA).ne']
        rw [Finset.sum_congr rfl hmul]
        exact (Finset.sum_fiberwise_of_maps_to
          (fun r _ ↦ Finset.mem_image_of_mem yPt (Finset.mem_univ r))
          (fun r ↦ aWt r • vPt r)).trans hv_sum
      have hw_bary : ∑ a ∈ A, lam a • a = D.projW i w.1 := by
        have h1 : ∑ a ∈ A, lam a • a = ∑ r : M, aWt r • yPt r := by
          have hstep : ∀ a ∈ A, lam a • a = ∑ r ∈ fib a, aWt r • yPt r := fun a _ ↦ by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
          rw [Finset.sum_congr rfl hstep]
          exact Finset.sum_fiberwise_of_maps_to
            (fun r _ ↦ Finset.mem_image_of_mem yPt (Finset.mem_univ r)) fun r ↦ aWt r • yPt r
        rw [h1]
        calc ∑ r : M, aWt r • D.projW i (vPt r)
            = D.projW i (∑ r : M, aWt r • vPt r) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ (map_smul _ _ _).symm
          _ = D.projW i v := by rw [hv_sum]
          _ = D.projW i w.1 := by rw [← D.projW_projTotal i v, hproj]
      -- Apply Lemma 3.11 (`exists_convexComb_barycentric_eq`) in `D.W i`.
      let pWi (a : ↥A) : D.W i := ⟨a.1, hGW i (hA_Gi a.1 a.2)⟩
      have hcomb_Wi : ∑ a : ↥A, lam a.1 • pWi a = ⟨D.projW i w.1, D.projW_mem_W i w.1⟩ := by
        apply Subtype.ext
        have hmap := map_sum (D.W i).subtype (fun a : ↥A ↦ lam a.1 • pWi a) Finset.univ
        change (∑ a : ↥A, lam a.1 • pWi a).1 = ∑ a : ↥A, lam a.1 • a.1 at hmap
        exact hmap.trans ((Finset.sum_coe_sort A (fun a ↦ lam a • a)).trans hw_bary)
      obtain ⟨σs, τ, bary, hσs, hτ0, hτ1, hlam_eq⟩ :=
        exists_convexComb_barycentric_eq pWi
          (fun a : ↥A ↦ (hlam_pos a.1 a.2).le)
          ((Finset.sum_coe_sort A lam).trans hlam_sum)
          hcomb_Wi
      let zOf (σ : Finset ↥A) : V := ∑ a ∈ σ, bary σ a • uPt a.1
      have hz_mem (σ : Finset ↥A) (hσmem : σ ∈ σs) :
          zOf σ ∈ (Convex.itrFromEmpty (t + 2) (D.gridFiberSystem GF SF)
            (seedParamAssign SF) w : Set V) := by
        obtain ⟨haff_Wi, hzero, hbpos, hbsum1, hbcomb_Wi⟩ := hσs σ hσmem
        have hbcomb : ∑ a ∈ σ, bary σ a • a.1 = D.projW i w.1 := by
          have hval := congrArg Subtype.val hbcomb_Wi
          simpa [pWi] using hval
        have hσ_ne : σ.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hbsum1
        let σV : Finset V := σ.map ⟨Subtype.val, Subtype.val_injective⟩
        by_cases hcard1 : σ.card = 1
        · obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hcard1
          simp only [Finset.sum_singleton] at hbsum1 hbcomb
          have ha₀_eq : a₀.1 = D.projW i w.1 := by simpa [hbsum1] using hbcomb
          have hz_eq : zOf {a₀} = uPt a₀.1 := by simp [zOf, hbsum1]
          rw [hz_eq]
          have hu₀ := hu_itr a₀.1 a₀.2
          have hpt_eq : (⟨D.replaceCoord i w.1 a₀.1, hshift_GF a₀.1 (hA_Gi a₀.1 a₀.2)⟩ : ↥GF) = w :=
            Subtype.ext (by simp [ha₀_eq])
          rw [hpt_eq, Convex.itrFromEmpty_def] at hu₀
          rw [Convex.itrFromEmpty_def]
          exact Convex.itr_le_succ (t + 1) (D.gridFiberSystem GF SF) ⊥ (seedParamAssign SF) w hu₀
        · have hcard2 : 2 ≤ σV.card := by
            have hpos_card : 1 ≤ σ.card := hσ_ne.card_pos
            simp only [σV, Finset.card_map]; omega
          have hcard_le : σV.card ≤ Module.finrank ℝ (D.W i) + 1 := by
            have h1 := haff_Wi.card_le_finrank_succ
            have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range fun j : σ ↦ pWi j.1))
            simp only [Fintype.card_coe, σV, Finset.card_map] at h1 ⊢
            omega
          have hσV_W : ∀ x ∈ σV, x ∈ D.W i := fun x hx ↦ by
            obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
            exact hGW i (hA_Gi a.1 a.2)
          let eσ : ↥σV ≃ ↥σ :=
            { toFun := fun x ↦
                let hxA : x.1 ∈ A := let ⟨a, _, hax⟩ := Finset.mem_map.mp x.2; hax ▸ a.2
                ⟨⟨x.1, hxA⟩, by
                  obtain ⟨a, haσ, hax⟩ := Finset.mem_map.mp x.2
                  have heq : (⟨x.1, hxA⟩ : ↥A) = a := Subtype.ext (by simpa using hax.symm)
                  rwa [heq]⟩
              invFun := fun a ↦ ⟨a.1.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have haff_V : AffineIndependent ℝ (fun x : ↥σV ↦ (x.1 : V)) := by
            have haff' : AffineIndependent ℝ (fun j : ↥σ ↦ (j.1.1 : V)) :=
              haff_Wi.map' (D.W i).subtype.toAffineMap Subtype.val_injective
            exact haff'.comp_embedding eσ.toEmbedding
          let β : V → ℝ := fun x ↦ if hx : x ∈ A then bary σ ⟨x, hx⟩ else 0
          have hβ_pos : ∀ x ∈ σV, 0 < β x := fun x hx ↦ by
            obtain ⟨a, haσ, rfl⟩ := Finset.mem_map.mp hx
            simpa [β, a.2] using hbpos a haσ
          have hβ_sum : ∑ x ∈ σV, β x = 1 := by
            rw [Finset.sum_map]
            refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hbsum1
            simp [β, a.2]
          have hβ_comb : ∑ x ∈ σV, β x • x = D.projW i w.1 := by
            rw [Finset.sum_map]
            refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hbcomb
            simp [β, a.2]
          have hvalid : D.IsValidGridSimplex GF i w σV := by
            rw [D.isValidGridSimplex_def]
            exact ⟨hσV_W, hcard2, hcard_le, haff_V,
              fun x hx ↦ by
                obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
                exact hshift_GF a.1 (hA_Gi a.1 a.2),
              ⟨β, hβ_pos, hβ_sum, hβ_comb⟩⟩
          have hβ_eq_bary : ∀ x ∈ σV, baryWeightsOfValid hvalid x = β x :=
            unique_barycentric_weights haff_V
              (baryWeightsOfValid_spec hvalid).2.1 (baryWeightsOfValid_spec hvalid).2.2
              hβ_sum hβ_comb
          rw [Convex.itrFromEmpty_def, Convex.itr_succ, Convex.coe_knasterTarskiOp_apply]
          refine subset_convexHull ℝ _ (Or.inr ?_)
          rw [evalPoly_gridFiberSystem]
          refine Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨σV, mem_iUnion.mpr ⟨hvalid, ?_⟩⟩⟩)
          have hz_attach : zOf σ = ∑ x ∈ σV.attach, baryWeightsOfValid hvalid x.1 • uPt x.1 := by
            rw [Finset.sum_congr rfl fun x _ ↦ by rw [hβ_eq_bary x.1 x.2],
              Finset.sum_attach σV (fun x ↦ β x • uPt x), Finset.sum_map]
            exact Finset.sum_congr rfl fun a _ ↦ by simp [β, a.2]
          rw [hz_attach]
          refine sum_smul_mem_sum_smul σV.attach _ _ _ fun x _ ↦ ?_
          obtain ⟨a, _, hax⟩ := Finset.mem_map.mp x.2
          have hxA : x.1 ∈ A := hax ▸ a.2
          rw [← Convex.itrFromEmpty_def]
          exact hu_itr x.1 hxA
      have hv_final : v = ∑ σ ∈ σs, τ σ • zOf σ := by
        rw [← hv_eq_u, ← Finset.sum_coe_sort A (fun a ↦ lam a • uPt a)]
        simp_rw [hlam_eq, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hsub : ∑ a : ↥A, (τ σ * bary σ a) • uPt a.1 =
            ∑ a ∈ σ, (τ σ * bary σ a) • uPt a.1 :=
          (Finset.sum_subset (Finset.subset_univ σ) fun a _ ha ↦ by
            rw [(hσs σ ‹_›).2.1 a ha, mul_zero, zero_smul]).symm
        rw [hsub, Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ mul_smul (τ σ) (bary σ a) (uPt a.1)
      rw [hv_final]
      exact (Convex.itrFromEmpty (t + 2) (D.gridFiberSystem GF SF)
        (seedParamAssign SF) w).convex.sum_mem hτ0 hτ1 hz_mem

/-- For a sufficiently fine grid `G` for `S`, every fiber $G_\Lambda^{(\infty)}(S)_w$ ($w \in GF$)
is contained in the smallest solution of `D.gridFiberSystem GF SF`. -/
theorem Decomp.fiberAt_hull_subset_smallestSol_gridFiberSystem (D : Decomp V k)
    {G : Fin k → Set V} {S : Set V} (hfine : D.IsSufficientlyFineGrid G S)
    {GF SF : Finset V} (hGF : (GF : Set V) = D.gridSet G) (hSF : (SF : Set V) = S)
    (w : ↥GF) :
    D.fiberAt (hull D.admissibleDirs S) (w : V) ⊆
      (Convex.smallestSol (D.gridFiberSystem GF SF) (seedParamAssign SF) w : Set V) := by
  obtain ⟨hGfinW, _, hadm⟩ := (D.isSufficientlyFineGrid_iff G S).mp hfine
  intro v hv
  obtain ⟨hvw, hvH⟩ := D.mem_fiberAt_iff.mp hv
  obtain ⟨order, T, hTwitFor, _, hord_set, hgrid⟩ :=
    (D.admitsGriddedWitnessTree_iff G S v).mp (hadm v hvH)
  have hw_grid : w.1 ∈ D.gridSet G := by
    have hw' : w.1 ∈ (GF : Set V) := w.2; rwa [hGF] at hw'
  have hnonGrid_empty : D.nonGridCoords G v = ∅ := by
    ext j
    simp only [D.mem_nonGridCoords_iff, Finset.notMem_empty, iff_false, not_not]
    rw [← D.projW_projTotal j v, hvw]
    exact (D.mem_gridSet_iff.mp hw_grid).2 j
  have hord_nil : order = [] := List.eq_nil_iff_forall_not_mem.mpr fun j hj ↦
    Finset.notMem_empty j (hord_set.trans hnonGrid_empty ▸ List.mem_toFinset.mpr hj)
  subst hord_nil
  obtain ⟨rfl, hTwit⟩ := (D.isWitnessTreeFor_iff S T v).mp hTwitFor
  have hitr := griddedWitnessTree_val_mem_itrFromEmpty D (fun i ↦ (hGfinW i).2) hGF hSF
    T.height w T le_rfl hTwit hgrid hvw
  rw [← Convex.itrLimFromEmpty_eq_smallestSol, Convex.coe_itrLimFromEmpty_apply]
  exact mem_iUnion.mpr ⟨T.height + 1, hitr⟩

/-- `Finset`-indexed grid-fiber reduction: for $0 < k$ and any sufficiently fine grid `G` for `S`
with `(GF : Set V) = D.gridSet G` and `(SF : Set V) = S`, the lamination hull fibers
$G_\Lambda^{(\infty)}(S)_w$ ($w \in GF$) equal the smallest solution of `D.gridFiberSystem GF SF`
under `seedParamAssign SF`. -/
theorem Decomp.fiberAt_hull_eq_smallestSol_gridFiberSystem (D : Decomp V k) (hk : 0 < k)
    {G : Fin k → Set V} {S : Set V} (hfine : D.IsSufficientlyFineGrid G S)
    {GF SF : Finset V} (hGF : (GF : Set V) = D.gridSet G) (hSF : (SF : Set V) = S)
    (w : ↥GF) :
    D.fiberAt (hull D.admissibleDirs S) (w : V) =
      (Convex.smallestSol (D.gridFiberSystem GF SF) (seedParamAssign SF) w : Set V) :=
  Subset.antisymm
    (D.fiberAt_hull_subset_smallestSol_gridFiberSystem hfine hGF hSF w)
    (D.smallestSol_gridFiberSystem_subset_fiberAt_hull hk hSF.subset w)

/-- `Set.Finite`-indexed grid-fiber reduction: for $0 < k$, finite seed set `hS : S.Finite`, and
sufficiently fine grid `hfine : D.IsSufficientlyFineGrid G S`, the lamination hull fibers over
`D.gridSet G` equal the smallest solution of `D.gridFiberSystem` on
`(D.finite_gridSet _).toFinset` and `hS.toFinset`. -/
theorem Decomp.fiberAt_hull_eq_smallestSol_of_isSufficientlyFineGrid (D : Decomp V k) (hk : 0 < k)
    {G : Fin k → Set V} {S : Set V} (hS : S.Finite) (hfine : D.IsSufficientlyFineGrid G S)
    (w : (D.finite_gridSet (fun i ↦ (hfine.1 i).1)).toFinset) :
    D.fiberAt (hull D.admissibleDirs S) (w : V) =
      (Convex.smallestSol
        (D.gridFiberSystem (D.finite_gridSet (fun i ↦ (hfine.1 i).1)).toFinset hS.toFinset)
        (seedParamAssign hS.toFinset) w : Set V) :=
  D.fiberAt_hull_eq_smallestSol_gridFiberSystem hk hfine
    (Set.Finite.coe_toFinset _) hS.coe_toFinset w

end ReductionProof

end Lamination
end Papers.arxiv_2608_07794
