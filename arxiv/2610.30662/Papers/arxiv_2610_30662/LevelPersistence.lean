module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kharlampovich, Alina Vdovina, "Aleshin
   graphs are expanders", arXiv:2610.30662, https://arxiv.org/abs/2610.30662. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30662.SpectralExpansion

/-!
# Persistence of Level Eigenvalues on Aleshin Level Graphs

This module formalizes the Ramanujan definition and Lemma `\ref{lem:level-eigenvalues}` from
Section 5 (`\ref{sec:nonramanujan}`) of Kharlampovich and Vdovina (`arXiv:2610.30662`):
for $n \ge m$, the prefix pullback operator $L_{n,m}$ satisfies $K_n L_{n,m} = L_{n,m} K_m$,
scales squared $L^2$-norms by $2^{n-m}$, preserves the mean-zero subspace $H_m \to H_n$, and
carries every eigenvalue of $K_m|_{H_m}$ to an eigenvalue of $K_n|_{H_n}$.

## Main declarations

- **Ramanujan definition for regular multigraphs**:
  `IsRamanujanRegularMultigraph`.
- **Level prefix projection, pullback, and Lemma `\ref{lem:level-eigenvalues}`**:
  `prefixProj`, `prefixFiberEquiv`, `prefixProj_levelHom`, `levelPullback`, `sum_levelPullback`,
  `sum_sq_levelPullback`, `levelPullback_injective`, `aleshinAdj_mulVec_levelPullback`,
  `aleshinAdj_eigenvalue_persistence`, `aleshinAdjH_eigenvalue_persistence`.

## Source correspondence

Corresponds to `aleshin_graphs_are_expanders.tex`
(`arXiv:2610.30662`), Section 5 (lines 968–1034):
- Definition of Ramanujan multigraph (lines 971–976): `IsRamanujanRegularMultigraph`.
- `\ref{lem:level-eigenvalues}` (`\eqref{eq:level-pullback-norm}`,
  `\eqref{eq:level-intertwining}`):
  `prefixProj`, `levelPullback`, `sum_levelPullback`, `sum_sq_levelPullback`,
  `levelPullback_injective`, `aleshinAdj_mulVec_levelPullback`,
  `aleshinAdj_eigenvalue_persistence`, `aleshinAdjH_eigenvalue_persistence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30662

open Finset Matrix
open scoped InnerProductSpace

/-! ### 1. Ramanujan Definition for Regular Multigraphs -/

section RamanujanDef

/-- A connected $d$-regular multigraph with underlying simple graph $G$ and symmetric adjacency
matrix $K$ is *Ramanujan* if every real eigenvalue $\mu$ of $K$ other than the trivial values
$d$ and $-d$ satisfies $|\mu| \le 2\sqrt{d - 1}$ (`\ref{sec:nonramanujan}`, lines 971–976). -/
def IsRamanujanRegularMultigraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) (K : Matrix V V ℝ) (d : ℕ) : Prop :=
  G.Connected ∧
    ∀ (μ : ℝ) (f : V → ℝ),
      f ≠ 0 → K *ᵥ f = μ • f → μ ≠ (d : ℝ) → μ ≠ -(d : ℝ) →
        |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

end RamanujanDef

/-! ### 2. Prefix Pullback and Persistence of Level Eigenvalues (`\ref{lem:level-eigenvalues}`) -/

section LevelPersistence

/-- Prefix projection $\pi_{n,m} : V_n \to V_m$ deleting the last $n - m$ letters for $m \le n$
(line 984). -/
def prefixProj {m n : ℕ} (hmn : m ≤ n) (w : WordVec n) : WordVec m :=
  ⟨w.1.take m, by simp [w.2, Nat.min_eq_left hmn]⟩

/-- Underlying list of `prefixProj hmn w` is `w.1.take m`. -/
@[simp]
theorem prefixProj_val {m n : ℕ} (hmn : m ≤ n) (w : WordVec n) :
    (prefixProj hmn w).1 = w.1.take m := rfl

/-- Canonical decomposition $V_n \simeq V_m \times V_{n-m}$ into a length-$m$ prefix and a
length-$(n-m)$ suffix for $m \le n$. -/
def prefixFiberEquiv {m n : ℕ} (hmn : m ≤ n) : WordVec n ≃ WordVec m × WordVec (n - m) where
  toFun w := (prefixProj hmn w, ⟨w.1.drop m, by simp [w.2]⟩)
  invFun p := ⟨p.1.1 ++ p.2.1, by simp [p.1.2, p.2.2, Nat.add_sub_of_le hmn]⟩
  left_inv w := Subtype.ext (List.take_append_drop m w.1)
  right_inv p := by
    rcases p with ⟨v, u⟩
    ext1
    · exact Subtype.ext (List.take_left' v.2)
    · exact Subtype.ext (List.drop_left' v.2)

/-- Every rooted tree automorphism $g \in \mathrm{Aut}(X^*)$ commutes with prefix projection:
$\pi_{n,m}(g(w)) = g(\pi_{n,m}(w))$ (line 1013). -/
theorem prefixProj_levelHom {m n : ℕ} (hmn : m ≤ n) (g : TreeAut (Fin 2)) (w : WordVec n) :
    prefixProj hmn (TreeAut.levelHom n g w) = TreeAut.levelHom m g (prefixProj hmn w) := by
  apply Subtype.ext
  change (g w.1).take m = g (w.1.take m)
  have hsplit : w.1 = w.1.take m ++ w.1.drop m := (List.take_append_drop m w.1).symm
  have hlen : (g (w.1.take m)).length = m := by
    rw [TreeAut.length_apply, List.length_take, w.2, Nat.min_eq_left hmn]
  conv_lhs => rw [hsplit, TreeAut.apply_append]
  exact List.take_left' hlen

/-- Pullback operator $(L_{n,m} f)(w) = f(\pi_{n,m}(w))$ from $V_m$ to $V_n$ for $m \le n$
(line 987). -/
def levelPullback {m n : ℕ} (hmn : m ≤ n) (f : WordVec m → ℝ) (w : WordVec n) : ℝ :=
  f (prefixProj hmn w)

/-- Evaluation of `levelPullback hmn f` at `w`. -/
@[simp]
theorem levelPullback_apply {m n : ℕ} (hmn : m ≤ n) (f : WordVec m → ℝ) (w : WordVec n) :
    levelPullback hmn f w = f (prefixProj hmn w) := rfl

/-- Coordinate sum identity (`\eqref{eq:level-pullback-norm}`):
$\sum_{w \in V_n} (L_{n,m} f)(w) = 2^{n-m} \sum_{v \in V_m} f(v)$. -/
theorem sum_levelPullback {m n : ℕ} (hmn : m ≤ n) (f : WordVec m → ℝ) :
    ∑ w : WordVec n, levelPullback hmn f w = (2 : ℝ) ^ (n - m) * ∑ v : WordVec m, f v := by
  have heq : ∑ w : WordVec n, levelPullback hmn f w =
      ∑ p : WordVec m × WordVec (n - m), f p.1 := by
    refine Fintype.sum_equiv (prefixFiberEquiv hmn) _ _ fun w ↦ ?_
    rfl
  rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
  simp [WordVec_def]

/-- Squared $L^2$-norm scaling (`\eqref{eq:level-pullback-norm}`):
$\|L_{n,m} f\|^2 = 2^{n-m} \|f\|^2$. -/
theorem sum_sq_levelPullback {m n : ℕ} (hmn : m ≤ n) (f : WordVec m → ℝ) :
    ∑ w : WordVec n, (levelPullback hmn f w) ^ 2 =
      (2 : ℝ) ^ (n - m) * ∑ v : WordVec m, (f v) ^ 2 :=
  sum_levelPullback hmn (fun v ↦ (f v) ^ 2)

/-- `levelPullback hmn` is injective (line 997). -/
theorem levelPullback_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (levelPullback hmn) := by
  intro f g hfg
  ext v
  let w : WordVec n := (prefixFiberEquiv hmn).symm (v, List.Vector.replicate (n - m) 0)
  have hproj : prefixProj hmn w = v := by
    have hr := (prefixFiberEquiv hmn).apply_symm_apply (v, List.Vector.replicate (n - m) 0)
    exact congrArg Prod.fst hr
  have hw := congrFun hfg w
  simpa [levelPullback, hproj] using hw

/-- `levelPullback hmn` maps mean-zero functions to mean-zero functions (line 997). -/
theorem sum_levelPullback_eq_zero {m n : ℕ} (hmn : m ≤ n) {f : WordVec m → ℝ}
    (hf : ∑ v : WordVec m, f v = 0) :
    ∑ w : WordVec n, levelPullback hmn f w = 0 := by
  rw [sum_levelPullback hmn f, hf, mul_zero]

/-- Helper: `levelPullback hmn` intertwines permutation matrices of any `g : TreeAut (Fin 2)`. -/
private theorem permMat_levelHom_mulVec_levelPullback {m n : ℕ} (hmn : m ≤ n)
    (g : TreeAut (Fin 2)) (f : WordVec m → ℝ) :
    permMat ℝ (TreeAut.levelHom n g) *ᵥ levelPullback hmn f =
      levelPullback hmn (permMat ℝ (TreeAut.levelHom m g) *ᵥ f) := by
  ext w
  simp only [permMat_mulVec, levelPullback_apply, ← map_inv, prefixProj_levelHom]

/-- Lemma `\ref{lem:level-eigenvalues}` (`\eqref{eq:level-intertwining}`):
$K_n L_{n,m} = L_{n,m} K_m$ for all $n \ge m$. -/
theorem aleshinAdj_mulVec_levelPullback {m n : ℕ} (hmn : m ≤ n) (f : WordVec m → ℝ) :
    aleshinAdj n *ᵥ levelPullback hmn f = levelPullback hmn (aleshinAdj m *ᵥ f) := by
  have hfwd : ∀ s : AutomatonState,
      aleshinPermMat n s *ᵥ levelPullback hmn f =
        levelPullback hmn (aleshinPermMat m s *ᵥ f) := fun s ↦
    permMat_levelHom_mulVec_levelPullback hmn (aleshinAut s) f
  have hinv : ∀ s : AutomatonState,
      (aleshinPermMat n s)ᵀ *ᵥ levelPullback hmn f =
        levelPullback hmn ((aleshinPermMat m s)ᵀ *ᵥ f) := fun s ↦ by
    simp only [aleshinPermMat_def, permMat_transpose]
    exact permMat_levelHom_mulVec_levelPullback hmn (aleshinAut s)⁻¹ f
  ext w
  simp only [aleshinAdj_def, aleshinDirAdj_def, Matrix.add_mulVec, Matrix.transpose_add,
    Pi.add_apply, hfwd, hinv, levelPullback_apply]

/-- Lemma `\ref{lem:level-eigenvalues}` (real mean-zero persistence): for $n \ge m$, every
eigenvalue $\mu \in \mathbb{R}$ of $K_m$ with a nonzero mean-zero eigenvector $f$ is also an
eigenvalue of $K_n$ with nonzero mean-zero eigenvector $L_{n,m} f$. -/
theorem aleshinAdj_eigenvalue_persistence {m n : ℕ} (hmn : m ≤ n) {μ : ℝ}
    {f : WordVec m → ℝ} (hf_ne : f ≠ 0) (hf_sum : ∑ v : WordVec m, f v = 0)
    (heig : aleshinAdj m *ᵥ f = μ • f) :
    levelPullback hmn f ≠ 0 ∧
      (∑ w : WordVec n, levelPullback hmn f w = 0) ∧
      aleshinAdj n *ᵥ levelPullback hmn f = μ • levelPullback hmn f := by
  refine ⟨?_, sum_levelPullback_eq_zero hmn hf_sum, ?_⟩
  · intro h0
    apply hf_ne
    have h0' : levelPullback hmn f = levelPullback hmn 0 := by
      ext w
      exact congrFun h0 w
    exact levelPullback_injective hmn h0'
  · rw [aleshinAdj_mulVec_levelPullback hmn f, heig]
    ext w
    rfl

/-- Lemma `\ref{lem:level-eigenvalues}` on $H_n$: for $n \ge m$, every complex eigenvalue $\mu$ of
$K_m|_{H_m}$ is an eigenvalue of $K_n|_{H_n}$. -/
theorem aleshinAdjH_eigenvalue_persistence {m n : ℕ} (hmn : m ≤ n) {μ : ℂ}
    {f : meanZeroSubspaceComplex m} (hf_ne : f ≠ 0) (heig : aleshinAdjH m f = μ • f) :
    ∃ g : meanZeroSubspaceComplex n, g ≠ 0 ∧ aleshinAdjH n g = μ • g := by
  let gC : EuclideanSpace ℂ (WordVec n) :=
    WithLp.toLp 2 (fun w ↦ f.1.ofLp (prefixProj hmn w))
  have hgC_mem : gC ∈ meanZeroSubspaceComplex n := by
    rw [mem_meanZeroSubspaceComplex_iff]
    apply Complex.ext
    · have hre : (∑ w : WordVec n, gC.ofLp w).re =
          ∑ w : WordVec n, levelPullback hmn (fun v ↦ (f.1.ofLp v).re) w := by
        rw [Complex.re_sum]
        rfl
      rw [hre, sum_levelPullback_eq_zero hmn]
      · simp
      · have h0 := congrArg Complex.re (mem_meanZeroSubspaceComplex_iff.mp f.2)
        simpa [Complex.re_sum] using h0
    · have him : (∑ w : WordVec n, gC.ofLp w).im =
          ∑ w : WordVec n, levelPullback hmn (fun v ↦ (f.1.ofLp v).im) w := by
        rw [Complex.im_sum]
        rfl
      rw [him, sum_levelPullback_eq_zero hmn]
      · simp
      · have h0 := congrArg Complex.im (mem_meanZeroSubspaceComplex_iff.mp f.2)
        simpa [Complex.im_sum] using h0
  refine ⟨⟨gC, hgC_mem⟩, ?_, ?_⟩
  · intro hg0
    apply hf_ne
    ext v
    let w : WordVec n := (prefixFiberEquiv hmn).symm (v, List.Vector.replicate (n - m) 0)
    have hproj : prefixProj hmn w = v :=
      congrArg Prod.fst ((prefixFiberEquiv hmn).apply_symm_apply _)
    have hw := congrArg (fun z : meanZeroSubspaceComplex n ↦ z.1.ofLp w) hg0
    simpa [gC, hproj] using hw
  · ext w
    have h1 := congrArg (fun z : meanZeroSubspaceComplex m ↦ z.1.ofLp (prefixProj hmn w)) heig
    have hperm : ∀ (g : TreeAut (Fin 2)),
        (matCLM (toComplexMat (permMat ℝ (TreeAut.levelHom n g))) gC).ofLp w =
          (matCLM (toComplexMat (permMat ℝ (TreeAut.levelHom m g))) f.1).ofLp
            (prefixProj hmn w) := by
      intro g
      simp only [matCLM_apply_ofLp, toComplexMat_def, Matrix.map_apply, Matrix.mulVec, dotProduct,
        permMat_apply, apply_ite, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul,
        zero_mul]
      rw [Finset.sum_eq_single ((TreeAut.levelHom n g)⁻¹ w),
        Finset.sum_eq_single ((TreeAut.levelHom m g)⁻¹ (prefixProj hmn w))]
      · have hcomm : prefixProj hmn ((TreeAut.levelHom n g).symm w) =
            (TreeAut.levelHom m g).symm (prefixProj hmn w) :=
          prefixProj_levelHom hmn g⁻¹ w
        have hval := congrArg f.1.ofLp hcomm
        simpa [gC] using hval
      · intro v _ hv
        have hne : prefixProj hmn w ≠ TreeAut.levelHom m g v := fun h ↦ hv (by simp [h])
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro u _ hu
        have hne : w ≠ TreeAut.levelHom n g u := fun h ↦ hu (by simp [h])
        simp [hne]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    have hperm_s : ∀ s : AutomatonState,
        (matCLM (toComplexMat (aleshinPermMat n s)) gC).ofLp w =
          (matCLM (toComplexMat (aleshinPermMat m s)) f.1).ofLp (prefixProj hmn w) :=
      fun s ↦ hperm (aleshinAut s)
    have hperm_sinv : ∀ s : AutomatonState,
        (matCLM (toComplexMat (aleshinPermMat n s)ᵀ) gC).ofLp w =
          (matCLM (toComplexMat (aleshinPermMat m s)ᵀ) f.1).ofLp (prefixProj hmn w) := by
      intro s
      simp only [aleshinPermMat_def, permMat_transpose]
      exact hperm (aleshinAut s)⁻¹
    change (matCLM (toComplexMat (aleshinAdj n)) gC).ofLp w = μ * gC.ofLp w
    have h2 : (matCLM (toComplexMat (aleshinAdj m)) f.1).ofLp (prefixProj hmn w) =
        μ * f.1.ofLp (prefixProj hmn w) := h1
    simp only [aleshinAdj_def, aleshinDirAdj_def, Matrix.transpose_add, toComplexMat_add,
      matCLM_add, add_apply, WithLp.ofLp_add, Pi.add_apply, hperm_s, hperm_sinv] at h2 ⊢
    exact h2

end LevelPersistence

end Papers.arxiv_2610_30662
