module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Lukomskii, "Construction of step
   scaling functions in the Vilenkin group", arXiv:2608.16516, https://arxiv.org/abs/2608.16516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16516.BasicChainIso
public import Papers.arxiv_2608_16516.ConstructedTree
public import Papers.arxiv_2608_16516.StepRefinable

/-!
# Main Result: Existence of Step Refinable Functions (Theorem 3.1)

This module proves **Theorem 3.1** of Sergei Lukomskii (`arXiv:2608.16516`,
`VilenkStepRefFunc.tex`, lines 413--434):

1. `constructedTreeNode_satisfies_A1_A2`: for any $p > 1$, $1 \le M \le N$, and digit vector
   $\alpha = (\alpha_{-N}, \dots, \alpha_M) \in \{1, \dots, p-1\}^{N+M+1}$ whose length-$N$
   sliding windows $\mathbf{a}_{-N+1}, \dots, \mathbf{a}_{-N+M+1}$ are pairwise distinct, the
   constructed mask tree weights $\lambda_k = \text{constructedTreeNode } p\, M\, N\, \alpha\, k$
   satisfy $\lambda_0 = 1$, periodicity modulo $p^{N+1}$, Condition A1), and Condition A2).
2. `theorem3_1`: combining `constructedTreeNode_satisfies_A1_A2` with
   `exists_step_refinable_of_tree_conditions` yields an explicit trigonometric mask $m_0$, a
   Fourier-side refinable function $\widehat{\varphi} \in \mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$
   supported on $G_M^\bot$ and non-vanishing on $G_M^\bot \setminus G_{M-1}^\bot$, and a
   physical-space step scaling function $\varphi \in \mathfrak{D}_{G_M}(G_{-N})$.
3. `theorem3_1_of_basicChain`: transfers Theorem 3.1 via `vilenkinGroupEquivOfBasicChain` to any
   zero-dimensional locally compact Hausdorff abelian group $G$ equipped with a basic chain
   $(G_n)_{n \in \mathbb{Z}}$ of prime index $p$ and basic system $(g_n)_{n \in \mathbb{Z}}$.

## Main declarations

- `Papers.arxiv_2608_16516.constructedTreeNode_satisfies_A1_A2`: verification of $\lambda_0 = 1$,
  periodicity modulo $p^{N+1}$, `TreeConditionA1`, and `TreeConditionA2` for the constructed tree.
- `Papers.arxiv_2608_16516.theorem3_1`: **Theorem 3.1** on `VilenkinGroup p`.
- `Papers.arxiv_2608_16516.theorem3_1_of_basicChain`: **Theorem 3.1** on an abstract
  zero-dimensional LCA group $G$ with a basic chain.

## Source correspondence

Corresponds to `VilenkStepRefFunc.tex` (Section 2 lines 75--138
and Section 3, Theorem 3.1, lines 413--434).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2608_16516

/-- The constructed mask tree weights `constructedTreeNode p M N α` satisfy $\lambda_0 = 1$,
periodicity modulo $p^{N+1}$, Condition A1), and Condition A2) whenever $1 \le M \le N$,
$0 < \alpha_i < p$, and the $M + 1$ length-$N$ sliding windows of $\alpha$ are pairwise
distinct. -/
theorem constructedTreeNode_satisfies_A1_A2 {p M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {α : Fin (N + M + 1) → ℕ} (hα : ∀ i, 0 < α i ∧ α i < p)
    (hinj : Function.Injective (slidingWindow N M α)) :
    let lam := constructedTreeNode p M N α
    lam 0 = 1 ∧
      (∀ k : ℕ, k < p ^ (N + M + 1) → lam k = lam (k % p ^ (N + 1))) ∧
      TreeConditionA1 p N M lam ∧
      TreeConditionA2 p N M lam := by
  have hN : 1 ≤ N := le_trans hM hMN
  have hp_pos : 0 < p := pos_base_of_digits hα
  dsimp only
  refine ⟨constructedTreeNode_zero p M N α, fun k _ ↦ ?_, fun m hm ↦ ?_, ?_⟩
  · have hdiv := Nat.mod_add_div k (p ^ (N + 1))
    conv_lhs => rw [← hdiv, mul_comm]
    exact constructedTreeNode_periodic p M N α (k % p ^ (N + 1)) (k / p ^ (N + 1))
  · exact constructedTreeNode_branch_vanish hM hN hα hinj m (Finset.mem_Ico.mpr hm)
  · obtain ⟨hm_mem, hpath⟩ := constructedTreeNode_surviving_path hM hN hα
    exact ⟨pathLeafNat p M N α / p, Finset.mem_Ico.mp hm_mem,
      fun ν hν ↦ by rw [hpath ν hν]; exact one_ne_zero⟩

/-- **Theorem 3.1** (`VilenkStepRefFunc.tex`, lines 413--434): given $p > 1$, $1 \le M \le N$, and
base-$p$ coefficients $\alpha = (\alpha_{-N}, \dots, \alpha_M) \in \{1, \dots, p-1\}^{N+M+1}$
whose length-$N$ sliding windows
$\mathbf{a}_{-N+1} = (\alpha_{-N+1}, \dots, \alpha_0), \dots,
\mathbf{a}_{-N+M+1} = (\alpha_{-N+M+1}, \dots, \alpha_M)$
are pairwise distinct, the path
$n \to n\,\mathrm{div}\,p \to \cdots \to n\,\mathrm{div}^{N+M}\,p$
defines a trigonometric mask $m_0$, a Fourier-side refinable function
$\widehat{\varphi} \in \mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$ non-vanishing on
$G_M^\bot \setminus G_{M-1}^\bot$, and a physical-space step scaling function
$\varphi \in \mathfrak{D}_{G_M}(G_{-N})$. -/
theorem theorem3_1 {p M N : ℕ} [NeZero p] (hp : 1 < p) (hM : 1 ≤ M) (hMN : M ≤ N)
    {α : Fin (N + M + 1) → ℕ} (hα : ∀ i, 0 < α i ∧ α i < p)
    (hinj : Function.Injective (slidingWindow N M α)) :
    ∃ (β : (Fin (N + 1) → Fin p) → ℂ) (phiHat : VilenkinDual p → ℂ)
      (phi : VilenkinGroup p → ℂ),
      (∀ ψ ∈ dualAnnihilatorSubgroup p (-(N : ℤ)), vilenkinMask p N β ψ = 1) ∧
      InDualStepSpace p M N phiHat ∧
      InStepSpace p M N phi ∧
      (∀ χ : VilenkinDual p, phiHat χ = phiHat ((dilateDual p).symm χ) * vilenkinMask p N β χ) ∧
      (∃ χ ∈ dualAnnihilatorSubgroup p (M : ℤ),
        χ ∉ dualAnnihilatorSubgroup p ((M : ℤ) - 1) ∧ phiHat χ ≠ 0) ∧
      (∀ χ : VilenkinDual p, vilenkinFourier p phi χ = phiHat χ) := by
  obtain ⟨h0, hper, hA1, hA2⟩ := constructedTreeNode_satisfies_A1_A2 hM hMN hα hinj
  exact exists_step_refinable_of_tree_conditions hp hM hMN
    (constructedTreeNode p M N α) h0 hper hA1 hA2

/-- **Theorem 3.1 on a Zero-Dimensional LCA Group with a Basic Chain** (`VilenkStepRefFunc.tex`,
Section 2 lines 75--138 and Theorem 3.1 lines 413--434): for any zero-dimensional locally compact
Hausdorff abelian group $G$ equipped with a basic chain $(G_n)_{n \in \mathbb{Z}}$ of prime index
$p$ and a basic system $(g_n)_{n \in \mathbb{Z}}$ ($g_n \in G_n \setminus G_{n+1}$, $p g_n = 0$),
every digit vector $\alpha$ satisfying the hypotheses of Theorem 3.1 produces a topological
additive group isomorphism $e : \mathrm{VilenkinGroup}\, p \simeqₜ+ G$ and a nontrivial step
function $\varphi_G : G \to \mathbb{C}$ supported in $G_{-N}$ and constant on cosets of $G_M$
in $G$ whose pullback $\varphi = \varphi_G \circ e \in \mathfrak{D}_{G_M}(G_{-N})$ is a step
scaling function with $\widehat{\varphi} \in \mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$ non-vanishing
on $G_M^\bot \setminus G_{M-1}^\bot$. -/
theorem theorem3_1_of_basicChain
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [T2Space G]
    (p : ℕ) [Fact p.Prime]
    (G_n : ℤ → AddSubgroup G)
    (hG_open : ∀ n : ℤ, IsOpen (G_n n : Set G))
    (hG_basis : (𝓝 (0 : G)).HasBasis (fun _ : ℤ ↦ True) (fun n ↦ (G_n n : Set G)))
    (hG_anti : ∀ n : ℤ, G_n (n + 1) ≤ G_n n)
    (hG_iUnion : ⋃ n : ℤ, (G_n n : Set G) = Set.univ)
    (hG_iInter : ⋂ n : ℤ, (G_n n : Set G) = {0})
    (hG_card : ∀ n : ℤ, Nat.card (G_n n ⧸ (G_n (n + 1)).comap (G_n n).subtype) = p)
    (g : ℤ → G)
    (hg : ∀ n : ℤ, g n ∈ G_n n ∧ g n ∉ G_n (n + 1) ∧ p • g n = 0)
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {α : Fin (N + M + 1) → ℕ} (hα : ∀ i, 0 < α i ∧ α i < p)
    (hinj : Function.Injective (slidingWindow N M α)) :
    ∃ (e : VilenkinGroup p ≃ₜ+ G) (phi_G : G → ℂ)
      (β : (Fin (N + 1) → Fin p) → ℂ) (phiHat : VilenkinDual p → ℂ),
      (∀ n : ℤ, e (basicElem p n) = g n) ∧
      (∀ n : ℤ, e '' (filtrationSubgroup p n : Set (VilenkinGroup p)) = (G_n n : Set G)) ∧
      (∀ x : G, x ∉ G_n (-(N : ℤ)) → phi_G x = 0) ∧
      (∀ x : G, ∀ y ∈ G_n (M : ℤ), phi_G (y + x) = phi_G x) ∧
      InDualStepSpace p M N phiHat ∧
      InStepSpace p M N (fun x ↦ phi_G (e x)) ∧
      (∀ χ : VilenkinDual p, phiHat χ = phiHat ((dilateDual p).symm χ) * vilenkinMask p N β χ) ∧
      (∃ χ ∈ dualAnnihilatorSubgroup p (M : ℤ),
        χ ∉ dualAnnihilatorSubgroup p ((M : ℤ) - 1) ∧ phiHat χ ≠ 0) ∧
      (∀ χ : VilenkinDual p, vilenkinFourier p (fun x ↦ phi_G (e x)) χ = phiHat χ) := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  obtain ⟨e, he_basic, he_sub⟩ := vilenkinGroupEquivOfBasicChain p G_n hG_open hG_basis hG_anti
    hG_iUnion hG_iInter hG_card g hg
  obtain ⟨β, phiHat, phi, hmask0, hphiHat_dual, hphi_step, href, hsupp_exact, hfour⟩ :=
    theorem3_1 hp_prime.one_lt hM hMN hα hinj
  let phi_G : G → ℂ := fun x ↦ phi (e.symm x)
  have hpull : (fun x ↦ phi_G (e x)) = phi := by
    ext x
    dsimp only [phi_G]
    rw [e.symm_apply_apply]
  refine ⟨e, phi_G, β, phiHat, he_basic, he_sub, fun x hx ↦ ?_, fun x y hy ↦ ?_,
    hphiHat_dual, ?_, href, hsupp_exact, ?_⟩
  · apply hphi_step.1
    intro hmem
    apply hx
    have : e (e.symm x) ∈ (G_n (-(N : ℤ)) : Set G) := by
      rw [← he_sub]
      exact Set.mem_image_of_mem e hmem
    rwa [e.apply_symm_apply] at this
  · dsimp only [phi_G]
    have hy' : e.symm y ∈ filtrationSubgroup p (M : ℤ) := by
      have hy_img : y ∈ e '' (filtrationSubgroup p (M : ℤ) : Set (VilenkinGroup p)) := by
        rw [he_sub]
        exact hy
      obtain ⟨u, hu, rfl⟩ := hy_img
      rwa [e.symm_apply_apply]
    rw [map_add]
    exact hphi_step.2 (e.symm x) (e.symm y) hy'
  · rw [hpull]
    exact hphi_step
  · rw [hpull]
    exact hfour

end Papers.arxiv_2608_16516
