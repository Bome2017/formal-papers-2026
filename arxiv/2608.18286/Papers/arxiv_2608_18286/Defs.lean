module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Nik Stopar,
   Wolfgang Trutschnig, "How far are $d$-dimensional copulas with uniform $(d-1)$-marginals from
   (total) independence?", arXiv:2608.18286, https://arxiv.org/abs/2608.18286, DOI:
   https://doi.org/10.1016/j.spl.2026.110948. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Copula.Multivariate.Calculus

/-!
# Submarginals, Uniform Copula Distance, and Law-to-Copula Construction

This module formalizes the foundational copula families and uniform-metric objects from Section 2
of Kokol Bukovšek, Stopar, and Trutschnig (`arXiv:2608.18286`) on the canonical carrier
`ProbabilityTheory.MultivariateCopula d`:

* Coordinate-erased `(d - 1)`-dimensional marginal copulas `marginalErase` (`A^{-j₀}`).
* The family `HasUniformSubmarginals` ($\mathcal{C}_d^{\Pi_{d-1}}$) of `d`-copulas all of whose
  `(d - 1)`-dimensional marginals equal the independence copula `MultivariateCopula.indep (d - 1)`,
  together with its convexity and permutation invariance.
* The linkage family `IsLinkageCopula` ($\hat{\mathcal{C}}_d$) of `(m + 1)`-copulas whose first `m`
  coordinates have independence marginal `MultivariateCopula.indep m`.
* The uniform supremum distance `uniformDist` ($d_\infty$) on `MultivariateCopula d`, its metric
  properties and attainment on `[0, 1]^d`, and the extremal distance `supUniformDistIndep`
  ($\Delta_{d_\infty}$).
* The canonical law-to-copula constructor `copulaOfLaw` associating a `MultivariateCopula d` to any
  `d`-tuple of measurable random variables with unit uniform marginal distributions.

## Main declarations

* `Papers.arxiv_2608_18286.marginalErase`: `(m + 1)`-copula marginal omitting coordinate `j₀`.
* `Papers.arxiv_2608_18286.eq_indep_one`: uniqueness of the `1`-dimensional copula.
* `Papers.arxiv_2608_18286.HasUniformSubmarginals`: predicate for $\mathcal{C}_{m+1}^{\Pi_m}$.
* `Papers.arxiv_2608_18286.IsLinkageCopula`: predicate for $\hat{\mathcal{C}}_{m+1}$.
* `Papers.arxiv_2608_18286.uniformDist`, `Papers.arxiv_2608_18286.supUniformDistIndep`:
  uniform metric $d_\infty$ and supremum $\Delta_{d_\infty}$ over $\mathcal{C}_{m+1}^{\Pi_m}$.
* `Papers.arxiv_2608_18286.copulaOfLaw`: canonical `MultivariateCopula d` of a uniform-marginal
  random vector.

## Source correspondence

* Section 2 (`\label{sec:2}`, `manuscript.tex`): definitions of
  $A^{-j_0}$, $\mathcal{C}_d^{\Pi_{d-1}}$, $\hat{\mathcal{C}}_d$, $d_\infty$, $\mathbf{X} \sim A$,
  and $\Delta_{d_\infty}$ (Section 3, eq. (3)).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_18286

/-! ### 1. Coordinate-Erased Marginals and Copula Families -/

/-- Canonical coordinate permutation on `Fin (m + 1)` sending `j₀` to `Fin.last m` and
`j₀.succAbove i` to `i.castSucc`. -/
private def eraseToLastPerm {m : ℕ} (j₀ : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.succAboveCases j₀ (Fin.last m) (fun i ↦ i.castSucc)
  invFun := Fin.lastCases j₀ (fun i ↦ j₀.succAbove i)
  left_inv := Fin.succAboveCases j₀ (by simp) (fun i ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun i ↦ by simp)

private lemma snoc_comp_eraseToLastPerm {m : ℕ} (j₀ : Fin (m + 1)) (u : Fin m → unitInterval) :
    (Fin.snoc u 1) ∘ eraseToLastPerm j₀ = Fin.insertNth j₀ 1 u := by
  ext k
  refine Fin.succAboveCases j₀ ?_ ?_ k
  · simp [eraseToLastPerm]
  · intro i
    simp [eraseToLastPerm]

/-- The `m`-dimensional marginal copula `A^{-j₀}` obtained from an `(m + 1)`-copula `C` by
setting coordinate `j₀` equal to `1` and projecting onto the remaining `m` coordinates. -/
def marginalErase {m : ℕ} (j₀ : Fin (m + 1)) (C : MultivariateCopula (m + 1)) :
    MultivariateCopula m where
  toFun u := C (Fin.insertNth j₀ 1 u)
  grounded' := fun u ⟨i, hi⟩ ↦
    C.map_eq_zero_of_apply_eq_zero (i := j₀.succAbove i) (by simp [hi])
  uniform_margin' i t := by
    have hins : Fin.insertNth j₀ 1 (Function.update (1 : Fin m → unitInterval) i t) =
        Function.update (1 : Fin (m + 1) → unitInterval) (j₀.succAbove i) t := by
      ext k
      refine Fin.succAboveCases j₀ ?_ ?_ k
      · simp
      · intro r
        rcases eq_or_ne r i with rfl | hri
        · simp
        · simp [hri]
    rw [hins, C.uniform_margin]
  hyperrectVol_nonneg' a b hab := by
    have heq : (fun u : Fin m → unitInterval ↦ C (Fin.insertNth j₀ 1 u)) =
        fun u ↦ (C.perm (eraseToLastPerm j₀)).marginalLast u := by
      ext u
      simp [← snoc_comp_eraseToLastPerm]
    rw [heq]
    exact ((C.perm (eraseToLastPerm j₀)).marginalLast).hyperrectVol_nonneg hab

/-- Pointwise evaluation of `marginalErase`. -/
@[simp, grind =]
theorem marginalErase_apply {m : ℕ} (j₀ : Fin (m + 1)) (C : MultivariateCopula (m + 1))
    (u : Fin m → unitInterval) :
    marginalErase j₀ C u = C (Fin.insertNth j₀ 1 u) := by
  rw [← MultivariateCopula.toFun_eq_coe]; rfl

/-- Erasing the last coordinate `Fin.last m` agrees with `MultivariateCopula.marginalLast`. -/
@[simp]
theorem marginalErase_last {m : ℕ} (C : MultivariateCopula (m + 1)) :
    marginalErase (Fin.last m) C = C.marginalLast := by
  ext u
  simp

/-- Every `1`-dimensional copula coincides with `MultivariateCopula.indep 1`. -/
theorem eq_indep_one (C : MultivariateCopula 1) : C = MultivariateCopula.indep 1 := by
  ext u
  have hu : u = Function.update (1 : Fin 1 → unitInterval) 0 (u 0) := by
    ext i
    fin_cases i
    simp
  rw [hu, C.uniform_margin 0 (u 0), (MultivariateCopula.indep 1).uniform_margin 0 (u 0)]

/-- Every `(m + 1)`-dimensional marginal of `MultivariateCopula.indep (m + 1)` equals
`MultivariateCopula.indep m`. -/
@[simp]
theorem marginalErase_indep {m : ℕ} (j₀ : Fin (m + 1)) :
    marginalErase j₀ (MultivariateCopula.indep (m + 1)) = MultivariateCopula.indep m := by
  ext u
  simp only [marginalErase_apply, MultivariateCopula.indep_apply]
  have hprod :
      (∏ k : Fin (m + 1),
        ((Fin.insertNth (α := fun _ ↦ unitInterval) j₀ 1 u k : unitInterval) : ℝ)) =
        ∏ i : Fin m, (u i : ℝ) := by
    rw [Fin.prod_univ_succAbove
      (fun k : Fin (m + 1) ↦
        ((Fin.insertNth (α := fun _ ↦ unitInterval) j₀ 1 u k : unitInterval) : ℝ)) j₀]
    simp
  exact hprod

/-- Predicate characterizing the family $\mathcal{C}_{m+1}^{\Pi_m}$ of `(m + 1)`-dimensional
copulas all of whose `m`-dimensional marginals coincide with the product copula `Π_m`. -/
def HasUniformSubmarginals {m : ℕ} (C : MultivariateCopula (m + 1)) : Prop :=
  ∀ j : Fin (m + 1), marginalErase j C = MultivariateCopula.indep m

/-- Definitional unfolding of `HasUniformSubmarginals`. -/
theorem hasUniformSubmarginals_def {m : ℕ} (C : MultivariateCopula (m + 1)) :
    HasUniformSubmarginals C ↔ ∀ j : Fin (m + 1), marginalErase j C = MultivariateCopula.indep m :=
  Iff.rfl

/-- Pointwise characterization of `HasUniformSubmarginals`: setting any single coordinate `j` to `1`
evaluates `C` to the product of the remaining `m` coordinates. -/
theorem hasUniformSubmarginals_iff_apply {m : ℕ} (C : MultivariateCopula (m + 1)) :
    HasUniformSubmarginals C ↔
      ∀ (j : Fin (m + 1)) (u : Fin m → unitInterval),
        C (Fin.insertNth j 1 u) = ∏ i : Fin m, (u i : ℝ) := by
  simp only [HasUniformSubmarginals, MultivariateCopula.ext_iff, marginalErase_apply,
    MultivariateCopula.indep_apply]

/-- The independence copula `MultivariateCopula.indep (m + 1)` belongs to
$\mathcal{C}_{m+1}^{\Pi_m}$. -/
@[simp]
theorem hasUniformSubmarginals_indep (m : ℕ) :
    HasUniformSubmarginals (MultivariateCopula.indep (m + 1)) :=
  fun j ↦ marginalErase_indep j

/-- Every `2`-dimensional copula belongs to $\mathcal{C}_2^{\Pi_1}$. -/
theorem hasUniformSubmarginals_two (C : MultivariateCopula 2) : HasUniformSubmarginals C :=
  fun j ↦ eq_indep_one (marginalErase j C)

/-- `HasUniformSubmarginals` is invariant under coordinate permutations `C.perm σ`. -/
theorem hasUniformSubmarginals_perm_iff {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (C : MultivariateCopula (m + 1)) :
    HasUniformSubmarginals (C.perm σ) ↔ HasUniformSubmarginals C := by
  have hperm (j : Fin (m + 1)) :
      ∃ (τ : Equiv.Perm (Fin m)),
        marginalErase j (C.perm σ) = (marginalErase (σ.symm j) C).perm τ := by
    let p : Fin (m + 1) := σ.symm j
    let f₁ : Fin m → {k : Fin (m + 1) // k ≠ p} :=
      fun i ↦ ⟨σ.symm (j.succAbove i), fun h ↦ Fin.succAbove_ne j i (σ.symm.injective h)⟩
    let f₂ : Fin m → {k : Fin (m + 1) // k ≠ p} :=
      fun i ↦ ⟨p.succAbove i, Fin.succAbove_ne p i⟩
    have hf₁ : Function.Injective f₁ := fun _ _ h ↦
      Fin.succAbove_right_injective (σ.symm.injective (Subtype.mk.inj h))
    have hf₂ : Function.Injective f₂ := fun _ _ h ↦
      Fin.succAbove_right_injective (Subtype.mk.inj h)
    let e₁ : Fin m ≃ {k : Fin (m + 1) // k ≠ p} :=
      Equiv.ofBijective f₁ ((Fintype.bijective_iff_injective_and_card f₁).mpr ⟨hf₁, by simp⟩)
    let e₂ : Fin m ≃ {k : Fin (m + 1) // k ≠ p} :=
      Equiv.ofBijective f₂ ((Fintype.bijective_iff_injective_and_card f₂).mpr ⟨hf₂, by simp⟩)
    let τ : Equiv.Perm (Fin m) := e₁.trans e₂.symm
    have hf_succ (i : Fin m) : σ (p.succAbove (τ i)) = j.succAbove i := by
      have h : p.succAbove (τ i) = σ.symm (j.succAbove i) :=
        congrArg Subtype.val (e₂.apply_symm_apply (e₁ i))
      rw [h, Equiv.apply_symm_apply]
    refine ⟨τ.symm, ?_⟩
    ext u
    simp only [marginalErase_apply, MultivariateCopula.perm_apply]
    congr 1
    ext k
    refine Fin.succAboveCases p ?_ ?_ k
    · simp [p]
    · intro i
      have harg : σ (p.succAbove i) = j.succAbove (τ.symm i) := by
        simpa using hf_succ (τ.symm i)
      simp only [Function.comp_apply, Fin.insertNth_apply_succAbove, harg]
      simp [p]
  refine ⟨fun h k ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨τ, hτ⟩ := hperm (σ k)
    have h1 := h (σ k)
    rw [hτ, Equiv.symm_apply_apply] at h1
    ext u
    have h2 := congrArg (fun D : MultivariateCopula m ↦ D (u ∘ τ.symm)) h1
    simp only [MultivariateCopula.perm_apply, MultivariateCopula.indep_apply,
      Function.comp_def, Equiv.symm_apply_apply] at h2 ⊢
    rw [h2]
    exact Equiv.prod_comp τ.symm (fun i ↦ (u i : ℝ))
  · obtain ⟨τ, hτ⟩ := hperm j
    rw [hτ, h (σ.symm j)]
    ext u
    simp only [MultivariateCopula.perm_apply, MultivariateCopula.indep_apply, Function.comp_apply]
    exact Equiv.prod_comp τ (fun i ↦ (u i : ℝ))

/-- Convex combinations preserve `HasUniformSubmarginals`. -/
theorem HasUniformSubmarginals.mix {m : ℕ} {C₁ C₂ : MultivariateCopula (m + 1)}
    (h₁ : HasUniformSubmarginals C₁) (h₂ : HasUniformSubmarginals C₂) (t : unitInterval) :
    HasUniformSubmarginals (MultivariateCopula.mix t C₁ C₂) := by
  intro j
  ext u
  have h1 := congrArg (fun D : MultivariateCopula m ↦ D u) (h₁ j)
  have h2 := congrArg (fun D : MultivariateCopula m ↦ D u) (h₂ j)
  simp only [marginalErase_apply, MultivariateCopula.mix_apply,
    MultivariateCopula.indep_apply] at h1 h2 ⊢
  rw [h1, h2]
  ring

/-- Predicate characterizing the linkage family $\hat{\mathcal{C}}_{m+1}$ of `(m + 1)`-copulas
whose first `m` coordinates have independence marginal `MultivariateCopula.indep m`. -/
def IsLinkageCopula {m : ℕ} (C : MultivariateCopula (m + 1)) : Prop :=
  C.marginalLast = MultivariateCopula.indep m

/-- Definitional unfolding of `IsLinkageCopula`. -/
theorem isLinkageCopula_def {m : ℕ} (C : MultivariateCopula (m + 1)) :
    IsLinkageCopula C ↔ C.marginalLast = MultivariateCopula.indep m := Iff.rfl

/-- Every copula in $\mathcal{C}_{m+1}^{\Pi_m}$ belongs to the linkage family
$\hat{\mathcal{C}}_{m+1}$. -/
theorem HasUniformSubmarginals.isLinkageCopula {m : ℕ} {C : MultivariateCopula (m + 1)}
    (hC : HasUniformSubmarginals C) : IsLinkageCopula C := by
  rw [isLinkageCopula_def, ← marginalErase_last]
  exact hC (Fin.last m)

/-- The independence copula belongs to the linkage family $\hat{\mathcal{C}}_{m+1}$. -/
@[simp]
theorem isLinkageCopula_indep (m : ℕ) :
    IsLinkageCopula (MultivariateCopula.indep (m + 1)) :=
  (hasUniformSubmarginals_indep m).isLinkageCopula

/-! ### 2. Uniform Copula Distance `d_∞` and Extremal Distance `Δ_{d_∞}` -/

/-- The uniform (supremum) distance $d_\infty(C_1, C_2) = \sup_{\mathbf{u} \in [0, 1]^d}
|C_1(\mathbf{u}) - C_2(\mathbf{u})|$ between two `d`-dimensional copulas. -/
def uniformDist {d : ℕ} (C₁ C₂ : MultivariateCopula d) : ℝ :=
  sSup (Set.range fun u : Fin d → unitInterval ↦ |C₁ u - C₂ u|)

/-- Definitional unfolding of `uniformDist`. -/
theorem uniformDist_def {d : ℕ} (C₁ C₂ : MultivariateCopula d) :
    uniformDist C₁ C₂ = sSup (Set.range fun u : Fin d → unitInterval ↦ |C₁ u - C₂ u|) := (rfl)

private lemma bddAbove_range_abs_sub {d : ℕ} (C₁ C₂ : MultivariateCopula d) :
    BddAbove (Set.range fun u : Fin d → unitInterval ↦ |C₁ u - C₂ u|) := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨|C₁ 0 - C₂ 0|, ?_⟩
    rintro _ ⟨u, rfl⟩
    rw [Subsingleton.elim u 0]
  · let _ : NeZero d := ⟨hd⟩
    refine ⟨2, ?_⟩
    rintro _ ⟨u, rfl⟩
    calc |C₁ u - C₂ u| ≤ |C₁ u| + |C₂ u| := abs_sub _ _
      _ = C₁ u + C₂ u := by
          rw [abs_of_nonneg (C₁.nonneg u), abs_of_nonneg (C₂.nonneg u)]
      _ ≤ 1 + 1 := add_le_add (C₁.le_one u) (C₂.le_one u)
      _ = 2 := by norm_num

/-- Pointwise bound `|C₁ u - C₂ u| ≤ uniformDist C₁ C₂`. -/
theorem abs_sub_le_uniformDist {d : ℕ} (C₁ C₂ : MultivariateCopula d)
    (u : Fin d → unitInterval) :
    |C₁ u - C₂ u| ≤ uniformDist C₁ C₂ :=
  le_csSup (bddAbove_range_abs_sub C₁ C₂) (Set.mem_range_self u)

/-- Nonnegativity of `uniformDist`. -/
theorem uniformDist_nonneg {d : ℕ} (C₁ C₂ : MultivariateCopula d) :
    0 ≤ uniformDist C₁ C₂ :=
  (abs_nonneg _).trans (abs_sub_le_uniformDist C₁ C₂ 0)

/-- Characterization of upper bounds on `uniformDist`. -/
theorem uniformDist_le_iff {d : ℕ} {C₁ C₂ : MultivariateCopula d} {M : ℝ} :
    uniformDist C₁ C₂ ≤ M ↔ ∀ u : Fin d → unitInterval, |C₁ u - C₂ u| ≤ M := by
  refine ⟨fun h u ↦ (abs_sub_le_uniformDist C₁ C₂ u).trans h, fun h ↦ ?_⟩
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact h u)

/-- Reflexivity of `uniformDist`. -/
@[simp]
theorem uniformDist_self {d : ℕ} (C : MultivariateCopula d) : uniformDist C C = 0 :=
  le_antisymm (uniformDist_le_iff.mpr fun _ ↦ by simp) (uniformDist_nonneg C C)

/-- Symmetry of `uniformDist`. -/
theorem uniformDist_symm {d : ℕ} (C₁ C₂ : MultivariateCopula d) :
    uniformDist C₁ C₂ = uniformDist C₂ C₁ := by
  simp only [uniformDist_def, abs_sub_comm]

/-- Triangle inequality for `uniformDist`. -/
theorem uniformDist_triangle {d : ℕ} (C₁ C₂ C₃ : MultivariateCopula d) :
    uniformDist C₁ C₃ ≤ uniformDist C₁ C₂ + uniformDist C₂ C₃ := by
  refine uniformDist_le_iff.mpr fun u ↦ ?_
  calc |C₁ u - C₃ u| ≤ |C₁ u - C₂ u| + |C₂ u - C₃ u| := abs_sub_le _ _ _
    _ ≤ uniformDist C₁ C₂ + uniformDist C₂ C₃ :=
        add_le_add (abs_sub_le_uniformDist C₁ C₂ u) (abs_sub_le_uniformDist C₂ C₃ u)

/-- Definiteness of `uniformDist`: `uniformDist C₁ C₂ = 0 ↔ C₁ = C₂`. -/
theorem uniformDist_eq_zero_iff {d : ℕ} (C₁ C₂ : MultivariateCopula d) :
    uniformDist C₁ C₂ = 0 ↔ C₁ = C₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ uniformDist_self C₁⟩
  ext u
  have hu := uniformDist_le_iff.mp h.le u
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hu)

/-- Compactness attainment: there exists `u★ ∈ [0, 1]^d` attaining
`|C₁ u★ - C₂ u★| = uniformDist C₁ C₂`. -/
theorem exists_abs_sub_eq_uniformDist {d : ℕ} (C₁ C₂ : MultivariateCopula d) :
    ∃ u : Fin d → unitInterval, |C₁ u - C₂ u| = uniformDist C₁ C₂ := by
  have hcont : Continuous fun u : Fin d → unitInterval ↦ |C₁ u - C₂ u| :=
    (C₁.continuous.sub C₂.continuous).abs
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  refine ⟨u, le_antisymm (abs_sub_le_uniformDist C₁ C₂ u) ?_⟩
  exact uniformDist_le_iff.mpr fun v ↦ hu (Set.mem_univ v)

/-- The supremum uniform distance $\Delta_{d_\infty} = \sup\{d_\infty(A, \Pi_{m+1}) :
A \in \mathcal{C}_{m+1}^{\Pi_m}\}$ for dimension `d = m + 1`. -/
def supUniformDistIndep (m : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ C : MultivariateCopula (m + 1),
    HasUniformSubmarginals C ∧ uniformDist C (MultivariateCopula.indep (m + 1)) = r}

/-- Definitional unfolding of `supUniformDistIndep`. -/
theorem supUniformDistIndep_def (m : ℕ) :
    supUniformDistIndep m =
      sSup {r : ℝ | ∃ C : MultivariateCopula (m + 1),
        HasUniformSubmarginals C ∧ uniformDist C (MultivariateCopula.indep (m + 1)) = r} := (rfl)

private lemma nonempty_uniformDist_set (m : ℕ) :
    {r : ℝ | ∃ C : MultivariateCopula (m + 1),
      HasUniformSubmarginals C ∧ uniformDist C (MultivariateCopula.indep (m + 1)) = r}.Nonempty :=
  ⟨0, MultivariateCopula.indep (m + 1), hasUniformSubmarginals_indep m, uniformDist_self _⟩

private lemma bddAbove_uniformDist_set (m : ℕ) :
    BddAbove {r : ℝ | ∃ C : MultivariateCopula (m + 1),
      HasUniformSubmarginals C ∧ uniformDist C (MultivariateCopula.indep (m + 1)) = r} := by
  refine ⟨2, ?_⟩
  rintro r ⟨C, _, rfl⟩
  exact uniformDist_le_iff.mpr fun u ↦ by
    calc |C u - MultivariateCopula.indep (m + 1) u|
        ≤ |C u| + |MultivariateCopula.indep (m + 1) u| := abs_sub _ _
      _ = C u + MultivariateCopula.indep (m + 1) u := by
          rw [abs_of_nonneg (C.nonneg u),
            abs_of_nonneg ((MultivariateCopula.indep (m + 1)).nonneg u)]
      _ ≤ 1 + 1 := add_le_add (C.le_one u) ((MultivariateCopula.indep (m + 1)).le_one u)
      _ = 2 := by norm_num

/-- Every `C` in $\mathcal{C}_{m+1}^{\Pi_m}$ satisfies
`uniformDist C (indep (m + 1)) ≤ supUniformDistIndep m`. -/
theorem uniformDist_indep_le_supUniformDistIndep {m : ℕ} {C : MultivariateCopula (m + 1)}
    (hC : HasUniformSubmarginals C) :
    uniformDist C (MultivariateCopula.indep (m + 1)) ≤ supUniformDistIndep m :=
  le_csSup (bddAbove_uniformDist_set m) ⟨C, hC, rfl⟩

/-- Upper bound characterization for `supUniformDistIndep m`. -/
theorem supUniformDistIndep_le {m : ℕ} {M : ℝ}
    (h : ∀ C : MultivariateCopula (m + 1),
      HasUniformSubmarginals C → uniformDist C (MultivariateCopula.indep (m + 1)) ≤ M) :
    supUniformDistIndep m ≤ M := by
  refine csSup_le (nonempty_uniformDist_set m) ?_
  rintro r ⟨C, hC, rfl⟩
  exact h C hC

/-! ### 3. Copula of a Uniform-Marginal Random Vector (`X ~ A`) -/

/-- The canonical `d`-dimensional copula induced by a `d`-tuple of measurable random variables
`X : Fin d → Ω → ℝ` on a probability space `(Ω, P)` each having unit uniform law
`P.map (X i) = unitUniformMeasure`. -/
def copulaOfLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : Fin d → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_unif : ∀ i, P.map (X i) = unitUniformMeasure) : MultivariateCopula d where
  toFun u := P.real {ω : Ω | ∀ i : Fin d, X i ω ≤ u i}
  grounded' u := by
    rintro ⟨i, hi⟩
    have hsub : {ω : Ω | ∀ j : Fin d, X j ω ≤ u j} ⊆ {ω : Ω | X i ω ≤ 0} := by
      intro ω hω
      simpa [hi] using hω i
    have hzero : P.real {ω : Ω | X i ω ≤ 0} = 0 := by
      have hmeas : MeasurableSet (Set.Iic (0 : ℝ)) := measurableSet_Iic
      have h0 : Set.Iic (0 : ℝ) ∩ Set.Icc 0 1 = {0} := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_singleton_iff]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge, h ▸ zero_le_one⟩⟩
      rw [measureReal_def, show {ω : Ω | X i ω ≤ 0} = X i ⁻¹' Set.Iic 0 from rfl,
        ← Measure.map_apply_of_aemeasurable (hX_meas i).aemeasurable hmeas, hX_unif i,
        unitUniformMeasure_def, Measure.restrict_apply hmeas, h0, measure_singleton,
        ENNReal.toReal_zero]
    exact le_antisymm ((measureReal_mono hsub).trans_eq hzero) measureReal_nonneg
  uniform_margin' i t := by
    have h_ae : {ω : Ω | ∀ j : Fin d,
        X j ω ≤ ((Function.update (1 : Fin d → unitInterval) i t j : unitInterval) : ℝ)} =ᵐ[P]
        {ω : Ω | X i ω ≤ t} := by
      have hall : ∀ᵐ ω ∂P, ∀ j : Fin d, X j ω ≤ 1 := by
        rw [ae_all_iff]
        intro j
        have hcompl : P {ω : Ω | ¬ X j ω ≤ 1} = 0 := by
          have hset : {ω : Ω | ¬ X j ω ≤ 1} = X j ⁻¹' Set.Ioi 1 := by
            ext ω
            simp only [Set.mem_ofPred_eq, not_le, Set.mem_preimage, Set.mem_Ioi]
          rw [hset, ← Measure.map_apply_of_aemeasurable (hX_meas j).aemeasurable measurableSet_Ioi,
            hX_unif j, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioi]
          have hinter : Set.Ioi (1 : ℝ) ∩ Set.Icc 0 1 = ∅ := by
            ext x
            simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_empty_iff_false, iff_false]
            intro ⟨h1, _, h2⟩
            linarith
          rw [hinter, measure_empty]
        exact hcompl
      refine Filter.eventuallyEqSet_iff.mpr ?_
      filter_upwards [hall] with ω hω
      refine ⟨fun h ↦ by simpa using h i, fun hi j ↦ ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · simpa using hi
      · rw [Function.update_of_ne hji, Pi.one_apply, Set.Icc.coe_one]
        exact hω j
    rw [measureReal_congr h_ae]
    have hset : {ω : Ω | X i ω ≤ t} = X i ⁻¹' Set.Iic (t : ℝ) := rfl
    rw [hset, measureReal_def,
      ← Measure.map_apply_of_aemeasurable (hX_meas i).aemeasurable measurableSet_Iic, hX_unif i,
      ← measureReal_def, measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨t.2.1, t.2.2⟩]
  hyperrectVol_nonneg' a b hab := by
    rw [hyperrectVol_measureReal_sublevel P X hX_meas hab]
    exact measureReal_nonneg

/-- Pointwise evaluation of `copulaOfLaw`. -/
@[simp, grind =]
theorem copulaOfLaw_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : Fin d → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_unif : ∀ i, P.map (X i) = unitUniformMeasure) (u : Fin d → unitInterval) :
    copulaOfLaw P X hX_meas hX_unif u = P.real {ω : Ω | ∀ i : Fin d, X i ω ≤ u i} := by
  rw [← MultivariateCopula.toFun_eq_coe]; rfl

/-- If the joint law of `X : Fin d → Ω → ℝ` is the `d`-fold product of `unitUniformMeasure`, then
`copulaOfLaw` equals `MultivariateCopula.indep d`. -/
theorem copulaOfLaw_eq_indep_of_map_eq_pi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (X : Fin d → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_unif : ∀ i, P.map (X i) = unitUniformMeasure)
    (hpi : P.map (fun ω i ↦ X i ω) = Measure.pi (fun _ : Fin d ↦ unitUniformMeasure)) :
    copulaOfLaw P X hX_meas hX_unif = MultivariateCopula.indep d := by
  ext u
  rw [copulaOfLaw_apply, MultivariateCopula.indep_apply]
  have hpre : {ω : Ω | ∀ i : Fin d, X i ω ≤ u i} =
      (fun ω i ↦ X i ω) ⁻¹' Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  have hmeas_vec : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  have hmeas_box : MeasurableSet (Set.pi Set.univ (fun i : Fin d ↦ Set.Iic (u i : ℝ))) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  rw [hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hmeas_vec.aemeasurable hmeas_box, hpi, Measure.pi_pi]
  rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨(u i).2.1, (u i).2.2⟩]

/-- Erasing coordinate `j₀` from `copulaOfLaw` gives the copula of the subvector
`fun i ↦ X (j₀.succAbove i)`. -/
theorem marginalErase_copulaOfLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (j₀ : Fin (m + 1)) (X : Fin (m + 1) → Ω → ℝ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_unif : ∀ i, P.map (X i) = unitUniformMeasure) :
    marginalErase j₀ (copulaOfLaw P X hX_meas hX_unif) =
      copulaOfLaw P (fun i ↦ X (j₀.succAbove i)) (fun _ ↦ hX_meas _) (fun _ ↦ hX_unif _) := by
  ext u
  simp only [marginalErase_apply, copulaOfLaw_apply]
  have h_ae : {ω : Ω | ∀ k : Fin (m + 1),
      X k ω ≤ ((Fin.insertNth (α := fun _ ↦ unitInterval) j₀ 1 u k : unitInterval) : ℝ)} =ᵐ[P]
      {ω : Ω | ∀ i : Fin m, X (j₀.succAbove i) ω ≤ u i} := by
    have hj₀ : ∀ᵐ ω ∂P, X j₀ ω ≤ 1 := by
      have hcompl : P {ω : Ω | ¬ X j₀ ω ≤ 1} = 0 := by
        have hset : {ω : Ω | ¬ X j₀ ω ≤ 1} = X j₀ ⁻¹' Set.Ioi 1 := by
          ext ω
          simp only [Set.mem_ofPred_eq, not_le, Set.mem_preimage, Set.mem_Ioi]
        rw [hset, ← Measure.map_apply_of_aemeasurable (hX_meas j₀).aemeasurable measurableSet_Ioi,
          hX_unif j₀, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioi]
        have hinter : Set.Ioi (1 : ℝ) ∩ Set.Icc 0 1 = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_empty_iff_false, iff_false]
          intro ⟨h1, _, h2⟩
          linarith
        rw [hinter, measure_empty]
      exact hcompl
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [hj₀] with ω hω
    refine ⟨fun h i ↦ by simpa using h (j₀.succAbove i), fun h k ↦ ?_⟩
    refine Fin.succAboveCases j₀ ?_ ?_ k
    · rw [Fin.insertNth_apply_same, Set.Icc.coe_one]
      exact hω
    · intro i
      simpa using h i
  exact measureReal_congr h_ae

/-- Permuting coordinates of `copulaOfLaw` by `σ : Equiv.Perm (Fin d)` corresponds to permuting
the random vector `X` by `σ.symm`. -/
theorem perm_copulaOfLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (σ : Equiv.Perm (Fin d)) (X : Fin d → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_unif : ∀ i, P.map (X i) = unitUniformMeasure) :
    (copulaOfLaw P X hX_meas hX_unif).perm σ =
      copulaOfLaw P (fun i ↦ X (σ.symm i)) (fun _ ↦ hX_meas _) (fun _ ↦ hX_unif _) := by
  ext u
  simp only [MultivariateCopula.perm_apply, copulaOfLaw_apply, Function.comp_apply]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h k ↦ by simpa using h (σ.symm k), fun h i ↦ by simpa using h (σ i)⟩

end Papers.arxiv_2608_18286
