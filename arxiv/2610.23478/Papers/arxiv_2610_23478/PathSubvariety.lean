module

public import PaperLib.Algebra.Semiring.LimitVariety
public import Papers.arxiv_2610_23478.PathComponents
public import Papers.arxiv_2610_23478.PathSemiring
public import Papers.arxiv_2610_23478.UniqueLimitW1
public import Papers.arxiv_2610_23478.AxiomaticObstruction
public import Papers.arxiv_2610_23478.SyntacticQuotients

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Proper Subvarieties of `U`, Finite-Basis Dichotomy, and Non-Cross Corollaries (§1, §6.3–§6.4)

This module formalizes the proper-subvariety reduction of Theorem `thm:path-limit`, the main
finite-basis dichotomy Theorem `thm:main`, Corollary `cor:path-distinct`, and Corollary
`cor:non-cross` of `arXiv:2610.23478`:

1. **`U ⊆ F` and bounded-path reduction (`§6.3–§6.4`)**:
   `pathSemiringInf_satisfies_fRelAxioms`, `varietyU_subset_varietyF`, and
   `proper_subvariety_varietyU_subset_varietyDN`, showing via cycle identities `χ_m`, explicit
   `T_k`-subsemiring embeddings from `(k + 1)`-edge walks, Birkhoff subdirect representation, and
   local finiteness of `F` that every proper subvariety `X ⊂ U` lies in `D_k` for some `k ≥ 2`.
2. **Theorem `thm:main` (`§1`)**:
   `varietyW_isFinitelyBasedClass_iff` and `hatMirrorWord_isFinitelyBased_iff`, establishing
   unconditionally for `n ≥ 1` that `Â_n` (equivalently `W_n`) is finitely based iff `n = 1`.
3. **Corollary `cor:path-distinct` (`§6.4`)**:
   `asymSquareAbsorbEq` (`xy + yx ≈ yx + y^2`), proving unconditionally that `U ≠ V(SR_6)` and
   `U ⊈ W_1`.
4. **Corollary `cor:non-cross` (`§6.4`)**:
   unconditional non-Crossness of `W_n` (`n ≥ 1`) and `W_∞`, strict containment `U ⊂ W_n`
   (`n ≥ 2`), and unconditional proof that `W_n` (`n ≥ 2`) is not a limit variety.
-/

public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### `U ⊆ F` and Proper Subvariety Reduction into `D_k` -/

section PathSubvarietyReduction

private lemma pathSemiringInf_powSucc_three (x : PathSemiringInf) :
    powSucc x 3 = DirGraphSemiring.infty := by
  rw [powSucc_succ, powSucc_two_dirGraphSemiring, ← DirGraphSemiring.zero_eq, zero_mul]

private lemma pathSemiringInf_satisfies_pathBaseFAxioms :
    ∀ e ∈ pathBaseFAxioms, SatisfiesEquation PathSemiringInf e.2.1 e.2.2 := by
  intro e he
  simp only [pathBaseFAxioms_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> intro v
  · simp only [realize_powSuccTerm, Term.realize_var, powSucc_two_dirGraphSemiring]
  · simp only [realize_addTerm, realize_powSuccTerm, Term.realize_var,
      powSucc_two_dirGraphSemiring, ← pathSemiringInf_flatZero_eq, add_flatZero]
  · simp only [realize_powSuccTerm, Term.realize_var, powSucc_one_dirGraphSemiring,
      powSucc_two_dirGraphSemiring]
  · simp only [realize_powSuccTerm, Term.realize_var, pathSemiringInf_powSucc_three,
      powSucc_two_dirGraphSemiring]
  · simp only [realize_mulTerm, realize_mul3Term, realize_powSuccTerm, Term.realize_var,
      DirGraphSemiring.mul_four_eq_infty, powSucc_two_dirGraphSemiring]

private lemma pathSemiringInf_satisfies_pathMAxiom :
    SatisfiesEquation PathSemiringInf pathMAxiom.2.1 pathMAxiom.2.2 := by
  intro v
  let v6 : Fin 6 → PathSemiringInf := v
  change (addTerm (mul3Term (.var 0) (.var 1) (.var 2))
      (mul3Term (.var 3) (.var 4) (.var 5))).realize v6 =
    (addTerm (addTerm (mul3Term (.var 0) (.var 1) (.var 2))
      (mul3Term (.var 3) (.var 4) (.var 5)))
      (mul3Term (.var 0) (.var 4) (.var 2))).realize v6
  simp only [realize_addTerm, realize_mul3Term, Term.realize_var]
  let lhs := v6 0 * v6 1 * v6 2 + v6 3 * v6 4 * v6 5
  change lhs = lhs + v6 0 * v6 4 * v6 2
  by_cases h0 : lhs = DirGraphSemiring.infty
  · rw [h0, ← pathSemiringInf_flatZero_eq, flatZero_add]
  · have hflat : lhs ≠ flatZero PathSemiringInf := by rwa [pathSemiringInf_flatZero_eq]
    have h1 : v6 0 * v6 1 * v6 2 = v6 3 * v6 4 * v6 5 := eq_of_add_ne_flatZero hflat
    have hlhs1 : v6 0 * v6 1 * v6 2 = lhs := by dsimp only [lhs]; rw [← h1, add_self]
    have hlhs2 : v6 3 * v6 4 * v6 5 = lhs := h1.symm.trans hlhs1
    obtain ⟨_, _, _, hy, _, _⟩ := DirGraphSemiring.mul_three_ne_infty_iff.mp (hlhs1 ▸ h0)
    obtain ⟨_, _, _, hv, _, _⟩ := DirGraphSemiring.mul_three_ne_infty_iff.mp (hlhs2 ▸ h0)
    rw [hv, ← hy, hlhs1, add_self]

private lemma dirGraph_e_mul_ne_omega (t : PathSemiringInf) :
    DirGraphSemiring.e * t ≠ DirGraphSemiring.omega ∧
      t * DirGraphSemiring.e ≠ DirGraphSemiring.omega :=
  ⟨DirGraphSemiring.e_mul_ne_omega t, DirGraphSemiring.mul_e_ne_omega t⟩

private lemma pathSemiringInf_satisfies_pathEAxioms :
    ∀ e ∈ pathEAxioms, SatisfiesEquation PathSemiringInf e.2.1 e.2.2 := by
  intro eq0 heq v
  simp only [pathEAxioms_def, Finset.mem_insert, Finset.mem_singleton] at heq
  rcases heq with rfl | rfl
  · let v5 : Fin 5 → PathSemiringInf := v
    change (addTerm (mul3Term (.var 0) (.var 1) (.var 2))
        (mulTerm (.var 1) (.var 3))).realize v5 =
      (powSuccTerm (.var 4) 2).realize v5
    simp only [realize_addTerm, realize_mul3Term, realize_mulTerm, realize_powSuccTerm,
      Term.realize_var, powSucc_two_dirGraphSemiring]
    by_contra hne
    have hflat : v5 0 * v5 1 * v5 2 + v5 1 * v5 3 ≠ flatZero PathSemiringInf := by
      rwa [pathSemiringInf_flatZero_eq]
    have heq : v5 0 * v5 1 * v5 2 = v5 1 * v5 3 := eq_of_add_ne_flatZero hflat
    have hne1 : v5 0 * v5 1 * v5 2 ≠ DirGraphSemiring.infty := by
      intro h0; apply hne; rw [← heq, h0, add_self]
    obtain ⟨i, j, hx, hy, hz, hed⟩ := DirGraphSemiring.mul_three_ne_infty_iff.mp hne1
    have hw : v5 0 * v5 1 * v5 2 = DirGraphSemiring.omega := by
      rw [hx, hy, hz]; exact DirGraphSemiring.mul_three_eq_omega_of_edge hed
    exact (dirGraph_e_mul_ne_omega (v5 3)).1 (by rw [← hy, ← heq, hw])
  · let v5 : Fin 5 → PathSemiringInf := v
    change (addTerm (mul3Term (.var 0) (.var 1) (.var 2))
        (mulTerm (.var 3) (.var 1))).realize v5 =
      (powSuccTerm (.var 4) 2).realize v5
    simp only [realize_addTerm, realize_mul3Term, realize_mulTerm, realize_powSuccTerm,
      Term.realize_var, powSucc_two_dirGraphSemiring]
    by_contra hne
    have hflat : v5 0 * v5 1 * v5 2 + v5 3 * v5 1 ≠ flatZero PathSemiringInf := by
      rwa [pathSemiringInf_flatZero_eq]
    have heq : v5 0 * v5 1 * v5 2 = v5 3 * v5 1 := eq_of_add_ne_flatZero hflat
    have hne1 : v5 0 * v5 1 * v5 2 ≠ DirGraphSemiring.infty := by
      intro h0; apply hne; rw [← heq, h0, add_self]
    obtain ⟨i, j, hx, hy, hz, hed⟩ := DirGraphSemiring.mul_three_ne_infty_iff.mp hne1
    have hw : v5 0 * v5 1 * v5 2 = DirGraphSemiring.omega := by
      rw [hx, hy, hz]; exact DirGraphSemiring.mul_three_eq_omega_of_edge hed
    exact (dirGraph_e_mul_ne_omega (v5 3)).2 (by rw [← hy, ← heq, hw])

private lemma dirGraph_exists_u_of_cond_triple {leftFlag : Bool} {a y r : PathSemiringInf}
    (hne : (if leftFlag then a * y * r else r * y * a) ≠ DirGraphSemiring.infty) :
    ∃ i : ℕ, a = DirGraphSemiring.u i := by
  cases leftFlag
  · obtain ⟨_, j, _, _, hb, _⟩ := DirGraphSemiring.mul_three_ne_infty_iff.mp hne; exact ⟨j, hb⟩
  · obtain ⟨i, _, ha, _, _, _⟩ := DirGraphSemiring.mul_three_ne_infty_iff.mp hne; exact ⟨i, ha⟩

private lemma dirGraph_cond_triple_eq_omega {leftFlag : Bool} {a y r : PathSemiringInf}
    (hne : (if leftFlag then a * y * r else r * y * a) ≠ DirGraphSemiring.infty) :
    (if leftFlag then a * y * r else r * y * a) = DirGraphSemiring.omega := by
  cases leftFlag <;> simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
  · obtain ⟨i, j, hr, hy, ha, hed⟩ := DirGraphSemiring.mul_three_ne_infty_iff.mp hne
    rw [hr, hy, ha]; exact DirGraphSemiring.mul_three_eq_omega_of_edge hed
  · obtain ⟨i, j, ha, hy, hr, hed⟩ := DirGraphSemiring.mul_three_ne_infty_iff.mp hne
    rw [ha, hy, hr]; exact DirGraphSemiring.mul_three_eq_omega_of_edge hed

private lemma pathSemiringInf_satisfies_pathVAxioms :
    ∀ e ∈ pathVAxioms, SatisfiesEquation PathSemiringInf e.2.1 e.2.2 := by
  intro eq0 heq
  rcases Finset.mem_image.mp heq with ⟨⟨leftA, leftB⟩, _, rfl⟩
  refine Eq.mpr (congrArg (fun eq : addIdempSemiring.FinEquation ↦
    SatisfiesEquation PathSemiringInf eq.2.1 eq.2.2) (pathVEq_def leftA leftB)) ?_
  intro v6
  have hreal (b : Bool) (i j l : Fin 6) :
      (if b then mul3Term (.var i) (.var j) (.var l)
        else mul3Term (.var l) (.var j) (.var i)).realize v6 =
        if b then v6 i * v6 j * v6 l else v6 l * v6 j * v6 i := by
    cases b <;> simp [realize_mul3Term, Term.realize_var]
  simp only [realize_addTerm, hreal, realize_mulTerm, realize_powSuccTerm, Term.realize_var,
    powSucc_two_dirGraphSemiring]
  let w1 := if leftA then v6 0 * v6 1 * v6 2 else v6 2 * v6 1 * v6 0
  let w2 := if leftB then v6 3 * v6 1 * v6 4 else v6 4 * v6 1 * v6 3
  change w1 + w2 + v6 0 * v6 3 = DirGraphSemiring.infty
  by_contra hne
  have hflat : (w1 + w2) + v6 0 * v6 3 ≠ flatZero PathSemiringInf := by
    rwa [pathSemiringInf_flatZero_eq]
  have hsum : w1 + w2 = v6 0 * v6 3 := eq_of_add_ne_flatZero hflat
  have h12_ne : w1 + w2 ≠ flatZero PathSemiringInf := fun h0 ↦
    hflat (by rw [h0, flatZero_add])
  have hw12 : w1 = w2 := eq_of_add_ne_flatZero h12_ne
  rw [pathSemiringInf_flatZero_eq] at h12_ne
  have hw1_ne : w1 ≠ DirGraphSemiring.infty := fun h0 ↦ h12_ne (by rw [← hw12, h0, add_self])
  have hw2_ne : w2 ≠ DirGraphSemiring.infty := hw12 ▸ hw1_ne
  obtain ⟨i, hi⟩ := dirGraph_exists_u_of_cond_triple hw1_ne
  obtain ⟨j, hj⟩ := dirGraph_exists_u_of_cond_triple hw2_ne
  have huu : v6 0 * v6 3 = DirGraphSemiring.infty := by
    rw [hi, hj, DirGraphSemiring.u_mul_u]
  exact hne (by rw [hsum, huu, add_self])

private lemma pathSemiringInf_satisfies_pathPAxioms :
    ∀ e ∈ pathPAxioms, SatisfiesEquation PathSemiringInf e.2.1 e.2.2 := by
  intro eq0 heq
  rcases Finset.mem_image.mp heq with ⟨⟨leftA, fwd⟩, _, rfl⟩
  refine Eq.mpr (congrArg (fun eq : addIdempSemiring.FinEquation ↦
    SatisfiesEquation PathSemiringInf eq.2.1 eq.2.2) (pathPEq_def leftA fwd)) ?_
  intro v6
  have hreal3 (b : Bool) :
      (if b then mul3Term (.var 0) (.var 1) (.var 2)
        else mul3Term (.var 2) (.var 1) (.var 0)).realize v6 =
        if b then v6 0 * v6 1 * v6 2 else v6 2 * v6 1 * v6 0 := by
    cases b <;> simp [realize_mul3Term, Term.realize_var]
  have hreal2 (b : Bool) (i₁ j₁ i₂ j₂ : Fin 6) :
      (if b then mulTerm (.var i₁) (.var j₁) else mulTerm (.var i₂) (.var j₂)).realize v6 =
        if b then v6 i₁ * v6 j₁ else v6 i₂ * v6 j₂ := by
    cases b <;> simp [realize_mulTerm, Term.realize_var]
  simp only [realize_addTerm, hreal3, hreal2, realize_powSuccTerm, Term.realize_var,
    powSucc_two_dirGraphSemiring]
  let w := if leftA then v6 0 * v6 1 * v6 2 else v6 2 * v6 1 * v6 0
  let e1 := if fwd then v6 0 * v6 3 else v6 4 * v6 3
  let e2 := if fwd then v6 3 * v6 4 else v6 3 * v6 0
  change w + e1 + e2 = DirGraphSemiring.infty
  by_contra hne
  have hflat : (w + e1) + e2 ≠ flatZero PathSemiringInf := by
    rwa [pathSemiringInf_flatZero_eq]
  have hwe2 : w + e1 = e2 := eq_of_add_ne_flatZero hflat
  have hw1_ne : w + e1 ≠ flatZero PathSemiringInf := fun h0 ↦ hflat (by rw [h0, flatZero_add])
  have hw_e1 : w = e1 := eq_of_add_ne_flatZero hw1_ne
  rw [pathSemiringInf_flatZero_eq] at hw1_ne
  have hw_ne : w ≠ DirGraphSemiring.infty := fun h0 ↦ hw1_ne (by rw [← hw_e1, h0, add_self])
  obtain ⟨i, ha⟩ := dirGraph_exists_u_of_cond_triple hw_ne
  have hw_om : w = DirGraphSemiring.omega := dirGraph_cond_triple_eq_omega hw_ne
  have he1_om : e1 = DirGraphSemiring.omega := hw_e1.symm.trans hw_om
  have he2_om : e2 = DirGraphSemiring.omega := by rw [← hwe2, ← hw_e1, add_self, hw_om]
  cases fwd
  · dsimp only [e1, e2] at he1_om he2_om
    simp only [Bool.false_eq_true, ↓reduceIte] at he1_om he2_om
    rw [ha] at he2_om
    rcases DirGraphSemiring.casesVal (v6 3) with h3 | h3 | h3 | ⟨j, h3⟩ | ⟨j, h3⟩ | ⟨j, h3⟩ <;>
      rw [h3] at he1_om he2_om
    · simp only [DirGraphSemiring.infty_mul] at he2_om
      exact absurd (congrArg DirGraphSemiring.val he2_om) (by simp)
    · simp only [DirGraphSemiring.omega_mul] at he2_om
      exact absurd (congrArg DirGraphSemiring.val he2_om) (by simp)
    · simp only [DirGraphSemiring.e_mul_u] at he2_om
      exact absurd (congrArg DirGraphSemiring.val he2_om) (by simp)
    · simp only [DirGraphSemiring.u_mul_u] at he2_om
      exact absurd (congrArg DirGraphSemiring.val he2_om) (by simp)
    · rw [DirGraphSemiring.mul_p] at he1_om
      exact absurd (congrArg DirGraphSemiring.val he1_om) (by simp)
    · simp only [DirGraphSemiring.q_mul_u] at he2_om
      exact absurd (congrArg DirGraphSemiring.val he2_om) (by simp)
  · dsimp only [e1, e2] at he1_om he2_om
    simp only [↓reduceIte] at he1_om he2_om
    rw [ha] at he1_om
    rcases DirGraphSemiring.casesVal (v6 3) with h3 | h3 | h3 | ⟨j, h3⟩ | ⟨j, h3⟩ | ⟨j, h3⟩ <;>
      rw [h3] at he1_om he2_om
    · simp only [DirGraphSemiring.mul_infty] at he1_om
      exact absurd (congrArg DirGraphSemiring.val he1_om) (by simp)
    · simp only [DirGraphSemiring.mul_omega] at he1_om
      exact absurd (congrArg DirGraphSemiring.val he1_om) (by simp)
    · simp only [DirGraphSemiring.u_mul_e] at he1_om
      exact absurd (congrArg DirGraphSemiring.val he1_om) (by simp)
    · simp only [DirGraphSemiring.u_mul_u] at he1_om
      exact absurd (congrArg DirGraphSemiring.val he1_om) (by simp)
    · simp only [DirGraphSemiring.u_mul_p] at he1_om
      exact absurd (congrArg DirGraphSemiring.val he1_om) (by simp)
    · rw [DirGraphSemiring.q_mul] at he2_om
      exact absurd (congrArg DirGraphSemiring.val he2_om) (by simp)

private lemma pathSemiringInf_satisfies_pathZAxiom :
    SatisfiesEquation PathSemiringInf pathZAxiom.2.1 pathZAxiom.2.2 := by
  refine Eq.mpr (congrArg (fun eq : addIdempSemiring.FinEquation ↦
    SatisfiesEquation PathSemiringInf eq.2.1 eq.2.2) pathZAxiom_def) ?_
  intro v5
  simp only [realize_addTerm, realize_mulTerm, realize_powSuccTerm, Term.realize_var,
    powSucc_two_dirGraphSemiring]
  by_contra hne
  have hflat : (v5 0 * v5 1 + v5 1 * v5 2) + v5 2 * v5 3 ≠ flatZero PathSemiringInf := by
    rwa [pathSemiringInf_flatZero_eq]
  have h012_3 : v5 0 * v5 1 + v5 1 * v5 2 = v5 2 * v5 3 := eq_of_add_ne_flatZero hflat
  have h01_ne : v5 0 * v5 1 + v5 1 * v5 2 ≠ flatZero PathSemiringInf := fun h0 ↦
    hflat (by rw [h0, flatZero_add])
  have h12 : v5 0 * v5 1 = v5 1 * v5 2 := eq_of_add_ne_flatZero h01_ne
  have h23 : v5 1 * v5 2 = v5 2 * v5 3 := by rw [← h012_3, ← h12, add_self]
  have h13 : v5 0 * v5 1 = v5 2 * v5 3 := h12.trans h23
  have hne1 : v5 0 * v5 1 ≠ DirGraphSemiring.infty := fun h ↦ by
    apply hne
    rw [← h012_3, ← h12, add_self, h, add_self]
  have hne3 : v5 2 * v5 3 ≠ DirGraphSemiring.infty := fun h ↦ hne1 (h13.trans h)
  rcases DirGraphSemiring.mul_ne_infty_iff.mp hne1 with
      ⟨i, h0, h1v⟩ | ⟨i, h0, h1v⟩ | ⟨i, j, hed, h0, h1v⟩ | ⟨i, j, _, h0, h1v⟩
  · rw [h0, h1v, DirGraphSemiring.u_mul_e] at h12
    rcases DirGraphSemiring.casesVal (v5 2) with h2 | h2 | h2 | ⟨k, h2⟩ | ⟨k, h2⟩ | ⟨k, h2⟩ <;>
      rw [h2] at h12
    · rw [DirGraphSemiring.mul_infty] at h12
      exact absurd (congrArg DirGraphSemiring.val h12) (by simp)
    · rw [DirGraphSemiring.mul_omega] at h12
      exact absurd (congrArg DirGraphSemiring.val h12) (by simp)
    · rw [DirGraphSemiring.e_mul_e] at h12
      exact absurd (congrArg DirGraphSemiring.val h12) (by simp)
    · rw [DirGraphSemiring.e_mul_u] at h12
      exact absurd (congrArg DirGraphSemiring.val h12) (by simp)
    · rw [DirGraphSemiring.e_mul_p] at h12
      exact absurd (congrArg DirGraphSemiring.val h12) (by simp)
    · rw [DirGraphSemiring.e_mul_q] at h12
      exact absurd (congrArg DirGraphSemiring.val h12) (by simp)
  · rw [h0, h1v, DirGraphSemiring.e_mul_u] at h12
    rcases DirGraphSemiring.casesVal (v5 2) with h2 | h2 | h2 | ⟨k, h2⟩ | ⟨k, h2⟩ | ⟨k, h2⟩ <;>
      rw [h2] at h12
    · rw [DirGraphSemiring.mul_infty] at h12
      exact absurd (congrArg DirGraphSemiring.val h12) (by simp)
    · rw [DirGraphSemiring.mul_omega] at h12
      exact absurd (congrArg DirGraphSemiring.val h12) (by simp)
    · rw [DirGraphSemiring.u_mul_e] at h12
      exact absurd (congrArg DirGraphSemiring.val h12) (by simp)
    · rw [DirGraphSemiring.u_mul_u] at h12
      exact absurd (congrArg DirGraphSemiring.val h12) (by simp)
    · rw [DirGraphSemiring.u_mul_p] at h12
      exact absurd (congrArg DirGraphSemiring.val h12) (by simp)
    · rw [DirGraphSemiring.u_mul_q] at h12
      classical
      split_ifs at h12 <;> exact absurd (congrArg DirGraphSemiring.val h12) (by simp)
  · have hw12 : v5 1 * v5 2 = DirGraphSemiring.omega := by
      rw [← h12, h0, h1v, DirGraphSemiring.p_mul_u]
      simp only [hed, ↓reduceIte]
    rw [h1v] at hw12
    rcases DirGraphSemiring.casesVal (v5 2) with h2 | h2 | h2 | ⟨k, h2⟩ | ⟨k, h2⟩ | ⟨k, h2⟩ <;>
      rw [h2] at hw12
    · rw [DirGraphSemiring.mul_infty] at hw12
      exact absurd (congrArg DirGraphSemiring.val hw12) (by simp)
    · rw [DirGraphSemiring.mul_omega] at hw12
      exact absurd (congrArg DirGraphSemiring.val hw12) (by simp)
    · rw [DirGraphSemiring.u_mul_e] at hw12
      exact absurd (congrArg DirGraphSemiring.val hw12) (by simp)
    · rw [DirGraphSemiring.u_mul_u] at hw12
      exact absurd (congrArg DirGraphSemiring.val hw12) (by simp)
    · rw [DirGraphSemiring.u_mul_p] at hw12
      exact absurd (congrArg DirGraphSemiring.val hw12) (by simp)
    · rw [h2, DirGraphSemiring.q_mul] at hne3
      exact hne3 rfl
  · have hinf : v5 1 * v5 2 = DirGraphSemiring.infty := by rw [h1v, DirGraphSemiring.q_mul]
    exact hne1 (h12.trans hinf)

/-- Every defining identity in `fRelAxioms` holds in `PathSemiringInf` (`T_∞`). -/
theorem pathSemiringInf_satisfies_fRelAxioms :
    ∀ e ∈ fRelAxioms, SatisfiesEquation PathSemiringInf e.2.1 e.2.2 := by
  intro e he
  simp only [fRelAxioms_def, Finset.mem_union, Finset.mem_singleton] at he
  rcases he with (((((h16 | hB) | rfl) | hE) | hV) | hP) | rfl
  · exact satisfies_flat16Axioms_of_isFlatSemiring e h16
  · exact pathSemiringInf_satisfies_pathBaseFAxioms e hB
  · exact pathSemiringInf_satisfies_pathMAxiom
  · exact pathSemiringInf_satisfies_pathEAxioms e hE
  · exact pathSemiringInf_satisfies_pathVAxioms e hV
  · exact pathSemiringInf_satisfies_pathPAxioms e hP
  · exact pathSemiringInf_satisfies_pathZAxiom

/-- Inclusion `U ⊆ F` (`§6.3`): the variety `U = V(T_∞)` is contained in the locally finite
ambient variety `F`. -/
theorem varietyU_subset_varietyF : varietyU ⊆ varietyF := by
  rw [varietyU_def]
  refine variety_subset_of_mem (isEquationalVariety_modelsFinEquations _) ?_
  rw [varietyF_def, mem_modelsFinEquations_iff]
  intro e he
  rw [satisfiesEquation_bundled_iff]
  rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with hai | hf
  · exact satisfies_aiAxioms e hai
  · exact pathSemiringInf_satisfies_fRelAxioms e hf

private lemma transGen_to_fin_walk {α : Type*} {R : α → α → Prop} {u v : α}
    (h : Relation.TransGen R u v) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (f : Fin (m + 1) → α),
      f 0 = u ∧ f (Fin.last m) = v ∧ ∀ i : Fin m, R (f i.castSucc) (f i.succ) := by
  induction h with
  | @single b huv =>
    exact ⟨1, le_rfl, ![u, b], rfl, rfl, fun i ↦ by fin_cases i; exact huv⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, hm, f, hf0, hfl, hstep⟩ := ih
    refine ⟨m + 1, by omega, Fin.snoc (α := fun _ ↦ α) f c, ?_, ?_, fun i ↦ ?_⟩
    · change Fin.snoc (α := fun _ ↦ α) f c (0 : Fin (m + 1)).castSucc = u
      rw [Fin.snoc_castSucc, hf0]
    · exact Fin.snoc_last (α := fun _ ↦ α) c f
    · refine Fin.lastCases ?_ ?_ i
      · change R (Fin.snoc (α := fun _ ↦ α) f c (Fin.last m).castSucc)
          (Fin.snoc (α := fun _ ↦ α) f c (Fin.last (m + 1)))
        rw [Fin.snoc_castSucc, Fin.snoc_last, hfl]
        exact hbc
      · intro j
        change R (Fin.snoc (α := fun _ ↦ α) f c j.castSucc.castSucc)
          (Fin.snoc (α := fun _ ↦ α) f c j.succ.castSucc)
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hstep j

private lemma pathEdge_acyclic_of_mem_varietyU {B : Type} [AddIdempSemiring B]
    (hBU : bundled B ∈ varietyU)
    (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation B e.2.1 e.2.2)
    (hsi : IsSubdirectlyIrreducible addIdempSemiring B)
    (htri : ∃ a b c : B, a * b * c ≠ pathInfty B hF hsi) (a : B) :
    ¬ Relation.TransGen (pathEdge B hF hsi htri) a a := by
  intro hcyc
  obtain ⟨m, hm, f, hf0, hfl, hstep⟩ := transGen_to_fin_walk hcyc
  have hsat : SatisfiesEquation B (cycleId m hm).2.1 (cycleId m hm).2.2 :=
    satisfiesEquation_bundled_iff.mp
      ((mem_variety_iff.mp hBU) (cycleId m hm)
        (satisfiesEquation_bundled_iff.mpr (pathSemiringInf_satisfies_cycleId hm)))
  let c : Fin m → B := fun i ↦ f i.castSucc
  have hc_edge (i : Fin m) :
      pathEdge B hF hsi htri (c i) (c ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
    by_cases hlt : i.1 + 1 < m
    · have hmod : (⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m).castSucc = i.succ :=
        Fin.ext (Nat.mod_eq_of_lt hlt)
      dsimp only [c]; rw [hmod]; exact hstep i
    · have heq : i.1 + 1 = m := by omega
      have hsucc : i.succ = Fin.last m := Fin.ext heq
      have hmod : (⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m).castSucc = 0 :=
        Fin.ext (by simp [heq])
      dsimp only [c]; rw [hmod, hf0, ← hfl, ← hsucc]; exact hstep i
  let val : Fin (m + 2) → B := fun j ↦
    if hj : j.1 < m then c ⟨j.1, hj⟩ else pathMiddle B hF hsi htri
  have hv := hsat val
  change (cycleIdLHS m hm).realize val = (cycleIdRHS m).realize val at hv
  have hrhs : (cycleIdRHS m).realize val = pathInfty B hF hsi := by
    rw [cycleIdRHS_def, realize_powSuccTerm, Term.realize_var]
    change (val ⟨m + 1, by omega⟩ * val ⟨m + 1, by omega⟩) * val ⟨m + 1, by omega⟩ =
      pathInfty B hF hsi
    exact cube_eq_pathInfty hF hsi _
  have hlhs : (cycleIdLHS m hm).realize val = pathOmega B hF hsi := by
    rw [realize_cycleIdLHS]
    refine natLE_antisymm
      (listSum_natLE_of_forall _ fun z hz ↦ ?_)
      (natLE_listSum_of_mem _ (List.mem_map.mpr ⟨⟨0, hm⟩, List.mem_finRange _, ?_⟩))
    · rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
      have hterm : val ⟨i.1, by omega⟩ * val ⟨m, by omega⟩ *
          val ⟨(i.1 + 1) % m, Nat.lt_of_lt_of_le (Nat.mod_lt _ hm) (by omega)⟩ =
          pathOmega B hF hsi := by
        simp only [val, i.isLt, ↓reduceDIte, lt_self_iff_false, Nat.mod_lt _ hm]
        exact hc_edge i
      exact hterm.symm ▸ natLE_refl _
    · have h0lt : (0 : ℕ) < m := hm
      simp only [val, h0lt, ↓reduceDIte, lt_self_iff_false, Nat.mod_lt _ hm]
      exact hc_edge ⟨0, hm⟩
  exact pathOmega_ne_pathInfty hF hsi (hlhs.symm.trans (hv.trans hrhs))

private lemma walk_transGen_of_lt {α : Type*} {R : α → α → Prop} {n : ℕ}
    {x : Fin (n + 1) → α} (hedges : ∀ i : Fin n, R (x i.castSucc) (x i.succ))
    {i j : Fin (n + 1)} (hij : i < j) : Relation.TransGen R (x i) (x j) := by
  obtain ⟨jval, hjlt⟩ := j
  induction jval generalizing i with
  | zero => exact (Nat.not_lt_zero i.1 hij).elim
  | succ m ih =>
    have hm_lt : m < n := Nat.lt_of_succ_lt_succ hjlt
    have hstep := hedges ⟨m, hm_lt⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | heq
    · exact .tail (ih (Nat.lt_succ_of_lt hm_lt) hlt) hstep
    · have hi : i = (⟨m, hm_lt⟩ : Fin n).castSucc := Fin.ext heq
      rw [hi]; exact .single hstep

/-- A directed `(k + 1)`-edge walk `x 0 → x 1 → ... → x (k + 1)` in an acyclic `pathEdge`-digraph
of a subdirectly irreducible member `B` of `F` yields an `addIdempSemiring`-embedding
`PathSemiringFin k ↪ B` onto `{∞, ω, e} ∪ {x (i+1), x (i+1) * e, e * x (i+1) | i : Fin k}`. -/
noncomputable def pathSemiringFinEmbeddingOfWalk {B : Type} [AddIdempSemiring B]
    (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation B e.2.1 e.2.2)
    (hsi : IsSubdirectlyIrreducible addIdempSemiring B)
    (htri : ∃ a b c : B, a * b * c ≠ pathInfty B hF hsi)
    (hacyc : ∀ a : B, ¬ Relation.TransGen (pathEdge B hF hsi htri) a a)
    {k : ℕ} (x : Fin (k + 2) → B)
    (hedges : ∀ j : Fin (k + 1), pathEdge B hF hsi htri (x j.castSucc) (x j.succ)) :
    PathSemiringFin k ↪[addIdempSemiring] B := by
  classical
  let _ := isFlatSemiring_of_fRel hF hsi
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have htr := walk_transGen_of_lt hedges hlt
      rw [hij] at htr
      exact (hacyc (x j) htr).elim
    · rfl
    · have htr := walk_transGen_of_lt hedges hgt
      rw [hij] at htr
      exact (hacyc (x j) htr).elim
  let v : Fin k → B := fun i ↦ x ⟨i.1 + 1, by omega⟩
  have hv_inj : Function.Injective v := fun i j hij ↦
    Fin.ext (by have := Fin.mk.inj (hx_inj hij); omega)
  let inf := pathInfty B hF hsi
  let om := pathOmega B hF hsi
  let e := pathMiddle B hF hsi htri
  have hin_edge (i : Fin k) : pathEdge B hF hsi htri (x ⟨i.1, by omega⟩) (v i) :=
    hedges ⟨i.1, by omega⟩
  have hout_edge (i : Fin k) : pathEdge B hF hsi htri (v i) (x ⟨i.1 + 2, by omega⟩) :=
    hedges ⟨i.1 + 1, by omega⟩
  have hvA (i : Fin k) : v i ∈ pathA B hF hsi := pathEdge_mem_left hF hsi (hout_edge i)
  have hvB (i : Fin k) : v i * e ∈ pathB B hF hsi :=
    (mem_pathB_iff hF hsi htri).mpr ⟨v i, rfl, _, hout_edge i⟩
  have hvC (i : Fin k) : e * v i ∈ pathC B hF hsi :=
    (mem_pathC_iff hF hsi htri).mpr ⟨v i, rfl, _, hin_edge i⟩
  have hvB_ne (i : Fin k) : v i * e ≠ inf :=
    (mul_pathMiddle_ne_infty_iff hF hsi htri (v i)).mpr ⟨_, hout_edge i⟩
  have hvC_ne (i : Fin k) : e * v i ≠ inf :=
    (pathMiddle_mul_ne_infty_iff hF hsi htri (v i)).mpr ⟨_, hin_edge i⟩
  have hv_edge_iff (i j : Fin k) :
      pathEdge B hF hsi htri (v i) (v j) ↔ pathEdgeFin k i j := by
    refine ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩
    · have heq := pathEdge_right_unique hF hsi htri hij (hout_edge i)
      have hidx := Fin.mk.inj (hx_inj heq)
      rw [pathEdgeFin_def]; omega
    · rw [pathEdgeFin_def] at hij
      have hj : v j = x ⟨i.1 + 2, by omega⟩ := by
        dsimp [v]; exact congrArg x (Fin.ext (by dsimp; omega))
      rw [hj]; exact hout_edge i
  have hdis := pathPartition_disjoint hF hsi
  have hmid := pathMiddle_props hF hsi htri
  have hnw := pathOmega_ne_pathInfty hF hsi
  let toB : PathSemiringFin k → B := fun z ↦ match z.val with
    | .infty => inf
    | .omega => om
    | .e => e
    | .u i => v i
    | .p i => v i * e
    | .q i => e * v i
  have htoB_inj : Function.Injective toB := by
    rintro ⟨a⟩ ⟨b⟩ hab
    have dAB := Set.disjoint_left.mp hdis.2.2.2.1
    have dAC := Set.disjoint_left.mp hdis.2.2.2.2.1
    have dBC := Set.disjoint_left.mp hdis.2.2.2.2.2
    cases a <;> cases b <;> dsimp only [toB] at hab
    · rfl
    · exact (hnw hab.symm).elim
    · exact (hmid.1 hab.symm).elim
    · exact (hdis.1.1 (show inf ∈ pathA B hF hsi from hab ▸ hvA _)).elim
    · exact (hdis.1.2.1 (show inf ∈ pathB B hF hsi from hab ▸ hvB _)).elim
    · exact (hdis.1.2.2 (show inf ∈ pathC B hF hsi from hab ▸ hvC _)).elim
    · exact (hnw hab).elim
    · rfl
    · exact (hmid.2.1 hab.symm).elim
    · exact (hdis.2.1.1 (show om ∈ pathA B hF hsi from hab ▸ hvA _)).elim
    · exact (hdis.2.1.2.1 (show om ∈ pathB B hF hsi from hab ▸ hvB _)).elim
    · exact (hdis.2.1.2.2 (show om ∈ pathC B hF hsi from hab ▸ hvC _)).elim
    · exact (hmid.1 hab).elim
    · exact (hmid.2.1 hab).elim
    · rfl
    · exact ((hdis.2.2.1 htri).1 (show e ∈ pathA B hF hsi from hab ▸ hvA _)).elim
    · exact ((hdis.2.2.1 htri).2.1 (show e ∈ pathB B hF hsi from hab ▸ hvB _)).elim
    · exact ((hdis.2.2.1 htri).2.2 (show e ∈ pathC B hF hsi from hab ▸ hvC _)).elim
    · exact (hdis.1.1 (show inf ∈ pathA B hF hsi from hab.symm ▸ hvA _)).elim
    · exact (hdis.2.1.1 (show om ∈ pathA B hF hsi from hab.symm ▸ hvA _)).elim
    · exact ((hdis.2.2.1 htri).1 (show e ∈ pathA B hF hsi from hab.symm ▸ hvA _)).elim
    · exact congrArg (DirGraphSemiring.mk ∘ DirGraphEl.u) (hv_inj hab)
    · exact (dAB (hvA _) (hab.symm ▸ hvB _)).elim
    · exact (dAC (hvA _) (hab.symm ▸ hvC _)).elim
    · exact (hdis.1.2.1 (show inf ∈ pathB B hF hsi from hab.symm ▸ hvB _)).elim
    · exact (hdis.2.1.2.1 (show om ∈ pathB B hF hsi from hab.symm ▸ hvB _)).elim
    · exact ((hdis.2.2.1 htri).2.1 (show e ∈ pathB B hF hsi from hab.symm ▸ hvB _)).elim
    · exact (dAB (hvA _) (hab ▸ hvB _)).elim
    · exact congrArg (DirGraphSemiring.mk ∘ DirGraphEl.p)
        (hv_inj (mul_pathMiddle_inj hF hsi hab (hvB_ne _)))
    · exact (dBC (hvB _) (hab.symm ▸ hvC _)).elim
    · exact (hdis.1.2.2 (show inf ∈ pathC B hF hsi from hab.symm ▸ hvC _)).elim
    · exact (hdis.2.1.2.2 (show om ∈ pathC B hF hsi from hab.symm ▸ hvC _)).elim
    · exact ((hdis.2.2.1 htri).2.2 (show e ∈ pathC B hF hsi from hab.symm ▸ hvC _)).elim
    · exact (dAC (hvA _) (hab ▸ hvC _)).elim
    · exact (dBC (hvB _) (hab ▸ hvC _)).elim
    · exact congrArg (DirGraphSemiring.mk ∘ DirGraphEl.q)
        (hv_inj (pathMiddle_mul_inj hF hsi hab (hvC_ne _)))
  have hadd : ∀ a b : PathSemiringFin k, toB (a + b) = toB a + toB b := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rw [add_self, add_self]
    · rw [add_eq_flatZero_of_ne hab, pathSemiringFin_flatZero_eq,
        add_eq_pathInfty_of_ne hF hsi (htoB_inj.ne hab)]
      rfl
  have htriple (i j : Fin k) :
      toB ⟨if pathEdgeFin k i j then .omega else .infty⟩ = v i * e * v j := by
    by_cases hij : pathEdgeFin k i j
    · simp only [hij, ↓reduceIte, toB]
      exact ((hv_edge_iff i j).mpr hij).symm
    · simp only [hij, ↓reduceIte, toB]
      symm
      by_contra hne
      exact hij ((hv_edge_iff i j).mp (triple_mul_eq_pathOmega_of_ne_infty hF hsi hne))
  have hmul : ∀ a b : PathSemiringFin k, toB (a * b) = toB a * toB b := by
    rintro ⟨a⟩ ⟨b⟩
    cases a with
    | infty =>
      change toB (DirGraphSemiring.infty * ⟨b⟩) = inf * toB ⟨b⟩
      rw [DirGraphSemiring.infty_mul]
      exact (pathInfty_mul hF hsi _).symm
    | omega =>
      cases b <;> exact (pathOmega_mul hF hsi _).symm
    | q i =>
      cases b <;> exact (mem_pathC_mul_eq_pathInfty hF hsi (hvC i) _).symm
    | e =>
      cases b with
      | infty => exact (mul_pathInfty hF hsi e).symm
      | omega => exact (mul_pathOmega hF hsi e).symm
      | e => exact hmid.2.2.1.symm
      | u j => rfl
      | p j => exact (mul_mem_pathB_eq_pathInfty hF hsi e (hvB j)).symm
      | q j =>
        change inf = e * (e * v j)
        rw [← mul_assoc, hmid.2.2.1, pathInfty_mul hF hsi]
    | u i =>
      cases b with
      | infty => exact (mul_pathInfty hF hsi (v i)).symm
      | omega => exact (mul_pathOmega hF hsi (v i)).symm
      | e => rfl
      | u j => exact (mem_pathA_mul_mem_pathA_eq_infty hF hsi (hvA i) (hvA j)).symm
      | p j => exact (mul_mem_pathB_eq_pathInfty hF hsi (v i) (hvB j)).symm
      | q j =>
        change toB ⟨if pathEdgeFin k i j then .omega else .infty⟩ = v i * (e * v j)
        rw [← mul_assoc]; exact htriple i j
    | p i =>
      cases b with
      | infty => exact (mul_pathInfty hF hsi (v i * e)).symm
      | omega => exact (mul_pathOmega hF hsi (v i * e)).symm
      | e =>
        change inf = v i * e * e
        rw [mul_assoc, hmid.2.2.1, mul_pathInfty hF hsi]
      | u j => exact htriple i j
      | p j => exact (mul_mem_pathB_eq_pathInfty hF hsi (v i * e) (hvB j)).symm
      | q j =>
        change inf = (v i * e) * (e * v j)
        rw [← mul_assoc]; exact (four_mul_eq_pathInfty hF hsi (v i) e e (v j)).symm
  exact ⟨⟨toB, htoB_inj⟩, fun fn xs ↦ by
    cases fn <;> simp only [CompatibleAddIdempSemiring.funMap_add,
      CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply]
    exacts [hadd (xs 0) (xs 1), hmul (xs 0) (xs 1)], fun rel _ ↦ rel.elim⟩

private lemma si_mem_satisfies_phiNEq_of_notMem {X : Set (Bundled.{0} addIdempSemiring.Structure)}
    (hXvar : IsEquationalVariety X) (hXU : X ⊆ varietyU) {k : ℕ} (hk : 2 ≤ k)
    (hk_not : bundled (PathSemiringFin k) ∉ X)
    {B : Type} [AddIdempSemiring B] (hBX : bundled B ∈ X)
    (hsi : IsSubdirectlyIrreducible addIdempSemiring B) :
    SatisfiesEquation B (phiNEq k).2.1 (phiNEq k).2.2 := by
  have hBU : bundled B ∈ varietyU := hXU hBX
  have hBF : bundled B ∈ varietyF := varietyU_subset_varietyF hBU
  have hF : ∀ e ∈ fRelAxioms, SatisfiesEquation B e.2.1 e.2.2 := fun e he ↦
    satisfiesEquation_bundled_iff.mp (satisfies_fRelAxioms_of_mem_varietyF hBF e he)
  rw [satisfies_phiNEq_iff hF hsi k]
  rintro ⟨x, y, hxy⟩
  have h0_om : x 0 * y * x 1 = pathOmega B hF hsi := hxy ⟨0, by omega⟩
  have h0_ne : x 0 * y * x 1 ≠ pathInfty B hF hsi := h0_om ▸ pathOmega_ne_pathInfty hF hsi
  have htri : ∃ a b c : B, a * b * c ≠ pathInfty B hF hsi := ⟨x 0, y, x 1, h0_ne⟩
  have hy_eq : y = pathMiddle B hF hsi htri := eq_pathMiddle_of_triple_ne_infty hF hsi htri h0_ne
  have hedges (j : Fin (k + 1)) : pathEdge B hF hsi htri (x j.castSucc) (x j.succ) := by
    rw [pathEdge_def, ← hy_eq]; exact hxy j
  have hacyc := pathEdge_acyclic_of_mem_varietyU hBU hF hsi htri
  let emb := pathSemiringFinEmbeddingOfWalk hF hsi htri hacyc x hedges
  have hcl := isEquationalVariety_iff_closed.mp hXvar
  exact hk_not (hcl.2.1 ⟨bundled B, hBX, ⟨emb⟩⟩)

private lemma mem_satisfies_phiNEq_of_notMem
    {X : Set (Bundled.{0} addIdempSemiring.Structure)}
    (hXvar : IsEquationalVariety X) (hXU : X ⊆ varietyU) {k : ℕ} (hk : 2 ≤ k)
    (hk_not : bundled (PathSemiringFin k) ∉ X)
    (M : Bundled.{0} addIdempSemiring.Structure) (hMX : M ∈ X) :
    SatisfiesEquation M (phiNEq k).2.1 (phiNEq k).2.2 := by
  have hcl := isEquationalVariety_iff_closed.mp hXvar
  intro v
  apply (birkhoffSubdirectEmbedding addIdempSemiring M).injective
  funext i
  rw [birkhoffSubdirectEmbedding_apply, birkhoffSubdirectEmbedding_apply,
    ← HomClass.realize_term i.1.quotMk, ← HomClass.realize_term i.1.quotMk]
  let Q : Bundled.{0} addIdempSemiring.Structure :=
    Bundled.of (c := addIdempSemiring.Structure) i.1.Quotient
  have hQX : Q ∈ X := hcl.1 (mem_classH_of_surjective hMX i.1.quotMk i.1.quotMk_surjective)
  have hQai : Q ∈ aiSemiringClass.{0} :=
    varietyF_subset_aiSemiringClass (varietyU_subset_varietyF (hXU hQX))
  let instQ : AddIdempSemiring Q := ofMemAiSemiringClass hQai
  have hstrQ : @toStructure Q instQ = Q.str := toStructure_ofMemAiSemiringClass hQai
  let _ : AddIdempSemiring Q := instQ
  have hQ_si : IsSubdirectlyIrreducible addIdempSemiring i.1.Quotient :=
    Congruence.isSubdirectlyIrreducible_quotient_iff.mpr i.2
  have hbundQ : bundled Q ∈ X := by
    have hb : bundled Q = Q := by
      rw [AddIdempSemiring.bundled_def Q, hstrQ]
    rwa [hb]
  have hsi_inst : @IsSubdirectlyIrreducible addIdempSemiring Q (@toStructure Q instQ) := by
    rw [hstrQ]; exact hQ_si
  have hsatQ := si_mem_satisfies_phiNEq_of_notMem hXvar hXU hk hk_not hbundQ hsi_inst
  rw [← satisfiesEquation_iff_of_toStructure_eq hstrQ] at hsatQ
  exact hsatQ (i.1.quotMk ∘ v)

/-- **Theorem `thm:path-limit` (proper-subvariety reduction)**: Every proper equational subvariety
`X ⊂ U` is contained in `D_k` (`varietyDN k`) for some `k ≥ 2`. -/
theorem proper_subvariety_varietyU_subset_varietyDN
    {X : Set (Bundled.{0} addIdempSemiring.Structure)}
    (hXvar : IsEquationalVariety X) (hXU : X ⊂ varietyU) :
    ∃ k : ℕ, 2 ≤ k ∧ X ⊆ varietyDN k := by
  have hex_k : ∃ k : ℕ, 2 ≤ k ∧ bundled (PathSemiringFin k) ∉ X := by
    by_contra hno; push Not at hno
    have hU_sub : varietyU ⊆ X := by
      rw [varietyU_eq_iSup_pathSemiringFin, varietyiSup_subset_iff hXvar]
      exact fun i ↦ variety_subset_of_mem hXvar (hno (i + 2) (by omega))
    exact hXU.2 hU_sub
  obtain ⟨k, hk, hk_not⟩ := hex_k
  refine ⟨k, hk, fun A hAX ↦ ?_⟩
  have hAF : A ∈ varietyF := varietyU_subset_varietyF (hXU.1 hAX)
  rw [varietyDN_def, mem_modelsFinEquations_iff]
  intro eq0 heq
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp heq) with rfl | hfb
  · exact mem_satisfies_phiNEq_of_notMem hXvar hXU.1 hk hk_not A hAX
  · exact mem_modelsFinEquations_iff.mp hAF eq0 (Finset.mem_coe.mpr hfb)

end PathSubvarietyReduction

/-! ### Theorem `thm:main`: Finite-Basis Dichotomy for `W_n` and `Â_n` -/

section MainDichotomy

/-- **Theorem `thm:main` (variety form)**: For every `n ≥ 1`, the variety `W_n` is finitely based
if and only if `n = 1`. -/
theorem varietyW_isFinitelyBasedClass_iff {n : ℕ} (hn : 1 ≤ n) :
    IsFinitelyBasedClass (varietyW n) ↔ n = 1 := by
  refine ⟨fun hfb ↦ ?_, fun h1 ↦ h1 ▸ isFinitelyBasedClass_varietyW_one⟩
  by_contra hne
  exact not_isFinitelyBasedClass_varietyW (by omega : 2 ≤ n) hfb

/-- **Theorem `thm:main` (algebra form)**: For every `n ≥ 1`, the zero-extended mirror-word
semiring `Â_n` (`HatMirrorWordSemiring n`) is finitely based if and only if `n = 1`. -/
theorem hatMirrorWord_isFinitelyBased_iff {n : ℕ} (hn : 1 ≤ n) :
    FirstOrder.Language.IsFinitelyBased addIdempSemiring (HatMirrorWordSemiring n) ↔ n = 1 := by
  rw [AddIdempSemiring.isFinitelyBased_iff_isFinitelyBasedClass_variety]
  exact varietyW_isFinitelyBasedClass_iff hn

end MainDichotomy

/-! ### Corollary `cor:path-distinct`: `U ≠ V(SR_6)` and `U ⊈ W_1` -/

section PathDistinctFromSR6

/-- Separating identity `xy + yx ≈ yx + y^2` (`cor:path-distinct`). -/
def asymSquareAbsorbEq : addIdempSemiring.FinEquation :=
  ⟨2, addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 1) (.var 0)),
    addTerm (mulTerm (.var 1) (.var 0)) (powSuccTerm (.var 1) 1)⟩

theorem asymSquareAbsorbEq_def :
    asymSquareAbsorbEq =
      ⟨2, addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 1) (.var 0)),
        addTerm (mulTerm (.var 1) (.var 0)) (powSuccTerm (.var 1) 1)⟩ := by rfl

theorem satisfies_asymSquareAbsorbEq_iff {S : Type*} [AddIdempSemiring S] :
    SatisfiesEquation S asymSquareAbsorbEq.2.1 asymSquareAbsorbEq.2.2 ↔
      ∀ x y : S, x * y + y * x = y * x + y * y := by
  rw [asymSquareAbsorbEq_def]
  refine ⟨fun h x y ↦ ?_, fun h v ↦ ?_⟩
  · simpa [realize_addTerm, realize_mulTerm, realize_powSuccTerm, Term.realize_var] using h ![x, y]
  · simpa [realize_addTerm, realize_mulTerm, realize_powSuccTerm, Term.realize_var] using
      h (v 0) (v 1)

/-- `PathSemiringInf` (`T_∞`) satisfies `asymSquareAbsorbEq` (`xy + yx ≈ yx + y^2`). -/
theorem pathSemiringInf_satisfies_asymSquareAbsorbEq :
    SatisfiesEquation PathSemiringInf asymSquareAbsorbEq.2.1 asymSquareAbsorbEq.2.2 := by
  rw [satisfies_asymSquareAbsorbEq_iff]
  intro x y
  by_contra hne
  have hsq : y * y = DirGraphSemiring.infty := DirGraphSemiring.mul_self_eq_infty y
  rw [hsq, ← pathSemiringInf_flatZero_eq, add_flatZero, pathSemiringInf_flatZero_eq] at hne
  have hflat : x * y + y * x ≠ flatZero PathSemiringInf := by
    rwa [pathSemiringInf_flatZero_eq]
  have heq0 : x * y = y * x := eq_of_add_ne_flatZero hflat
  have hne01 : x * y ≠ DirGraphSemiring.infty := fun h ↦ by
    apply hne
    rw [← heq0, add_self, h]
  rcases DirGraphSemiring.mul_ne_infty_iff.mp hne01 with
      ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, j, _, rfl, rfl⟩ | ⟨i, j, _, rfl, rfl⟩
  · have h := congrArg DirGraphSemiring.val heq0
    simp only [DirGraphSemiring.u_mul_e, DirGraphSemiring.e_mul_u,
      DirGraphSemiring.val_p, DirGraphSemiring.val_q] at h
    cases h
  · have h := congrArg DirGraphSemiring.val heq0
    simp only [DirGraphSemiring.e_mul_u, DirGraphSemiring.u_mul_e,
      DirGraphSemiring.val_q, DirGraphSemiring.val_p] at h
    cases h
  · rw [DirGraphSemiring.u_mul_p] at heq0
    exact hne01 heq0
  · rw [DirGraphSemiring.q_mul_u] at heq0
    exact hne01 heq0

/-- `SR6` refutes `asymSquareAbsorbEq` at `(e2, e6)`. -/
theorem not_satisfies_asymSquareAbsorbEq_sr6 :
    ¬ SatisfiesEquation SR6 asymSquareAbsorbEq.2.1 asymSquareAbsorbEq.2.2 := by
  rw [satisfies_asymSquareAbsorbEq_iff]
  push Not
  refine ⟨SR6.e2, SR6.e6, ?_⟩
  simp only [SR6.add_eq_addOp, SR6.addOp_def, SR6.mul_eq_mulOp, SR6.mulOp_def]
  decide

/-- `V(SR_6) ⊈ U` (unconditional). -/
theorem not_variety_sr6_subset_varietyU : ¬ (AddIdempSemiring.variety SR6 ⊆ varietyU) := by
  intro hsub
  have hmem : bundled SR6 ∈ varietyU := hsub (bundled_mem_variety SR6)
  rw [varietyU_def, mem_variety_iff] at hmem
  exact not_satisfies_asymSquareAbsorbEq_sr6
    (satisfiesEquation_bundled_iff.mp
      (hmem asymSquareAbsorbEq pathSemiringInf_satisfies_asymSquareAbsorbEq))

/-- **Corollary `cor:path-distinct` (part 1, unconditional)**: `U ≠ V(SR_6)`. -/
theorem varietyU_ne_variety_sr6 : varietyU ≠ AddIdempSemiring.variety SR6 :=
  fun heq ↦ not_variety_sr6_subset_varietyU heq.symm.subset

/-- **Corollary `cor:path-distinct` (part 2, unconditional)**: `U ⊈ W_1`. -/
theorem not_varietyU_subset_varietyW_one : ¬ (varietyU ⊆ varietyW 1) := by
  intro hUW
  have hHFB := isHereditarilyFinitelyBased_of_not_variety_sr6_subset
    isEquationalVariety_varietyU hUW not_variety_sr6_subset_varietyU
  exact not_isFinitelyBasedClass_varietyU
    (hHFB.isFinitelyBasedClass isEquationalVariety_varietyU)

end PathDistinctFromSR6

/-!
### Corollary `cor:non-cross`: Non-Crossness of `W_n`, `W_∞`, and Non-Limit of `W_n` (`n ≥ 2`)
-/

section NonCrossAndNonLimit

/-- `W_∞` is not finitely based (`ind:thm:main`). -/
theorem not_isFinitelyBasedClass_varietyWInf : ¬ IsFinitelyBasedClass varietyWInf :=
  not_isFinitelyBasedClass_of_between_varietyW_two_varietyWInf isEquationalVariety_varietyWInf
    (varietyW_le_varietyWInf (by omega : 2 ≤ 2)) Set.Subset.rfl

/-- **Corollary `cor:non-cross` (`n ≥ 2`, unconditional)**: `W_n` is not a Cross variety for any
`n ≥ 2`. -/
theorem not_isCrossVariety_varietyW_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsCrossVariety (varietyW n) :=
  fun hCross ↦ not_isFinitelyBasedClass_varietyW hn (isCrossVariety_iff.mp hCross).1

/-- **Corollary `cor:non-cross` (`W_∞`, unconditional)**: `W_∞` is not a Cross variety. -/
theorem not_isCrossVariety_varietyWInf : ¬ IsCrossVariety varietyWInf :=
  fun hCross ↦ not_isFinitelyBasedClass_varietyWInf (isCrossVariety_iff.mp hCross).1

/-- **Corollary `cor:non-cross` (`n = 1`, unconditional)**: `W_1` is not a Cross variety. -/
theorem not_isCrossVariety_varietyW_one : ¬ IsCrossVariety (varietyW 1) := by
  intro hCross
  exact not_isLimitVariety_of_subset_isHereditarilyFinitelyBasedClass
    hCross.isHereditarilyFinitelyBasedClass variety_sr6_subset_varietyW_one
    isLimitVariety_variety_sr6

/-- **Corollary `cor:non-cross` (`n ≥ 1`, unconditional)**: none of the varieties `W_n` (`n ≥ 1`)
is a Cross variety. -/
theorem not_isCrossVariety_varietyW {n : ℕ} (hn : 1 ≤ n) : ¬ IsCrossVariety (varietyW n) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact not_isCrossVariety_varietyW_one
  · exact not_isCrossVariety_varietyW_of_two_le hgt

/-- Constant-square identity `x^2 ≈ y^2` separating `U` from `W_n` (`n ≥ 1`). -/
def sqConstEq : addIdempSemiring.FinEquation :=
  ⟨2, mulTerm (.var 0) (.var 0), mulTerm (.var 1) (.var 1)⟩

theorem sqConstEq_def :
    sqConstEq = ⟨2, mulTerm (.var 0) (.var 0), mulTerm (.var 1) (.var 1)⟩ := by rfl

theorem satisfies_sqConstEq_iff {S : Type*} [AddIdempSemiring S] :
    SatisfiesEquation S sqConstEq.2.1 sqConstEq.2.2 ↔ ∀ x y : S, x * x = y * y := by
  dsimp only [sqConstEq]
  refine ⟨fun h x y ↦ ?_, fun h v ↦ ?_⟩
  · simpa [realize_mulTerm, Term.realize_var] using h ![x, y]
  · simpa [realize_mulTerm, Term.realize_var] using h (v 0) (v 1)

/-- `PathSemiringInf` (`T_∞`) satisfies `sqConstEq` (`x^2 ≈ y^2`). -/
theorem pathSemiringInf_satisfies_sqConstEq :
    SatisfiesEquation PathSemiringInf sqConstEq.2.1 sqConstEq.2.2 := by
  rw [satisfies_sqConstEq_iff]
  intro x y
  simp only [DirGraphSemiring.mul_self_eq_infty]

/-- For every `n ≥ 1`, `HatMirrorWordSemiring n` (`Â_n`) refutes `sqConstEq` (`0^2 = 0 ≠ a^2`). -/
theorem not_satisfies_sqConstEq_hatMirrorWord {n : ℕ} (hn : 1 ≤ n) :
    ¬ SatisfiesEquation (HatMirrorWordSemiring n) sqConstEq.2.1 sqConstEq.2.2 := by
  rw [satisfies_sqConstEq_iff]
  push Not
  let a : MirrorWordFlatSemiring n :=
    FlatWordSemiring.word (FreeSemigroup.of 0) (mirrorWord_letter_mem_wordSubwords hn (by omega))
  refine ⟨ZeroAdjunction.zero, ZeroAdjunction.of a, ?_⟩
  rw [ZeroAdjunction.zero_mul, ZeroAdjunction.of_mul_of]
  exact ZeroAdjunction.zero_ne_of (a * a)

/-- Strict containment `U ⊂ W_n` for every `n ≥ 2` (`cor:non-cross`). -/
theorem varietyU_ssubset_varietyW {n : ℕ} (hn : 2 ≤ n) : varietyU ⊂ varietyW n := by
  refine lt_of_le_of_ne (varietyU_subset_varietyW hn) fun heq ↦ ?_
  have hmem : bundled (HatMirrorWordSemiring n) ∈ varietyU := by
    rw [heq]; exact bundled_mem_variety (HatMirrorWordSemiring n)
  rw [varietyU_def, mem_variety_iff] at hmem
  exact not_satisfies_sqConstEq_hatMirrorWord (by omega : 1 ≤ n)
    (satisfiesEquation_bundled_iff.mp (hmem sqConstEq pathSemiringInf_satisfies_sqConstEq))

/-- **Corollary `cor:non-cross` (non-limit, unconditional)**: For every `n ≥ 2`, `W_n` is not a
limit variety. -/
theorem not_isLimitVariety_varietyW {n : ℕ} (hn : 2 ≤ n) : ¬ IsLimitVariety (varietyW n) :=
  fun hLim ↦ not_ssubset_of_isLimitVariety hLim isEquationalVariety_varietyU
    not_isFinitelyBasedClass_varietyU (varietyU_ssubset_varietyW hn)

end NonCrossAndNonLimit

end Papers.arxiv_2610_23478
