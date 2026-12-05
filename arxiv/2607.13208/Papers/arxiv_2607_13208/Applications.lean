module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Bedratyuk, "The Action of the Lie
   Algebra $\mathfrak{sl}_n$ on Colored Graphs and Multicolored Johnson Graphs",
   arXiv:2607.13208, https://arxiv.org/abs/2607.13208. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2607_13208.Spectrum

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.GroupTheory.Coset.Card
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Graph Properties and Applications of the Multicolored Johnson Graph

Formalizes Section 6 of Leonid Bedratyuk, *"The Action of the Lie
Algebra $\mathfrak{sl}_n$ on Colored Graphs and Multicolored Johnson Graphs"*, `arXiv:2607.13208`
under standard Lean axioms:

1. **Number of vertices and valency (`§6.1`)**: `v_\alpha`, `d_\alpha`, and regularity of
   `J(m; \alpha)`.
2. **Connectivity (`§6.2`)**: one-color case and Hamming-distance induction for `J(m; \alpha)`.
3. **The Hoffman bound (`§6.3`)**: spectral bridge with `adjOp m \alpha`, Theorem
   `\label{thm:hoffman}` (`\eqref{eq:hoffman}`), and two-state `\theta_{\min} = -\min(k, m - k)`.
4. **Worked example `J(3; (1, 1, 1))` (`§6.4`)**: Casimir spectrum `{3^1, 0^4, (-3)^1}`,
   `J(3; (1, 1, 1)) \cong K_{3,3}`, and sharpness `|S| \le 3`.

## Source correspondence

- `stattya_sl_n_colored_graphs_eng.tex`: Section 6 (`\label{sec:applications}`,
  lines 1248–1498).

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix InnerProductSpace

namespace Papers.arxiv_2607_13208

/-! ### 1. Number of Vertices and Valency (`§6.1`) -/

section VerticesAndValency

private lemma two_mul_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; linarith

/-- Vertex count `v_\alpha = |V(J(m; \alpha))| = m! / \prod_a \alpha_a!` (`§6.1`). -/
theorem card_multisliceVertex {m n : ℕ} {α : Fin n → ℕ} (hα : ∑ a : Fin n, α a = m) :
    Fintype.card (MultisliceVertex m n α) = m.factorial / ∏ a : Fin n, (α a).factorial := by
  have hq : Fintype.card (MultisliceVertex m n α) =
      Nat.card (Equiv.Perm (Fin m) ⧸ youngFiberSubgroup α hα) := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (quotientYoungFiberSubgroupEquiv α hα)).symm
  have hsub : Nat.card (youngFiberSubgroup α hα) = ∏ a : Fin n, (α a).factorial := by
    rw [Nat.card_congr (youngFiberSubgroupMulEquiv α hα).toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_pi]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fintype.card_perm, Fintype.card_subtype, ← wordProfile_def,
      congrFun (canonicalWord α hα).2 a]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (youngFiberSubgroup α hα)
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin, ← hq, hsub] at hlag
  exact Nat.eq_div_of_mul_eq_left
    (Finset.prod_pos fun a _ => Nat.factorial_pos (α a)).ne' hlag.symm

/-- Dimension of `\mathcal{C}_\alpha`: `\dim \mathcal{C}_\alpha = m! / \prod_a \alpha_a!`. -/
theorem finrank_weightSubspace_eq {m n : ℕ} {α : Fin n → ℕ} (hα : ∑ a : Fin n, α a = m) :
    Module.finrank ℂ (weightSubspace m α) = m.factorial / ∏ a : Fin n, (α a).factorial := by
  rw [Module.finrank_eq_card_basis (weightSubspaceBasis m α), card_multisliceVertex hα]

/-- Degree `d_\alpha = \sum_{a < b} \alpha_a \alpha_b` of `J(m; \alpha)`. -/
def degreeAlpha {n : ℕ} (α : Fin n → ℕ) : ℕ := ∑ a : Fin n, ∑ b ∈ Finset.Ioi a, α a * α b

theorem degreeAlpha_def {n : ℕ} (α : Fin n → ℕ) :
    degreeAlpha α = ∑ a : Fin n, ∑ b ∈ Finset.Ioi a, α a * α b := (rfl)

/-- Binomial identity `d_\alpha = \binom{m}{2} - \sum_a \binom{\alpha_a}{2}`. -/
theorem degreeAlpha_eq_choose_sub {m n : ℕ} {α : Fin n → ℕ} (hα : ∑ a, α a = m) :
    degreeAlpha α = m.choose 2 - ∑ a : Fin n, (α a).choose 2 := by
  have hsq : m * m = (∑ a : Fin n, α a * α a) + 2 * degreeAlpha α := by
    have hmul : m * m = ∑ a : Fin n, ∑ b : Fin n, α a * α b := by
      rw [← hα, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    have hsplit : ∀ a : Fin n, ∑ b : Fin n, α a * α b =
        α a * α a + ∑ b ∈ Finset.Ioi a, α a * α b + ∑ b ∈ Finset.Iio a, α a * α b := fun a => by
      have hu : (Finset.univ : Finset (Fin n)) = insert a (Finset.Ioi a ∪ Finset.Iio a) := by
        ext b; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
          Finset.mem_Iio, true_iff]; exact (eq_or_ne b a).imp id fun h => lt_or_gt_of_ne h.symm
      rw [hu, Finset.sum_insert (by simp), Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
        lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2))]; abel
    have hsym : (∑ a : Fin n, ∑ b ∈ Finset.Iio a, α a * α b) = degreeAlpha α := by
      rw [degreeAlpha_def, Finset.sum_sigma', Finset.sum_sigma']
      exact Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
        (fun p hp => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_Ioi.mpr (Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2)⟩)
        (by rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl)
        (fun p hp => ⟨⟨p.2, p.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_Iio.mpr (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2)⟩, rfl⟩)
        fun _ _ => mul_comm _ _
    simp_rw [hsplit] at hmul
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsym, ← degreeAlpha_def] at hmul; omega
  have hdiag : ∑ a : Fin n, α a * α a = 2 * (∑ a : Fin n, (α a).choose 2) + m := by
    rw [← hα, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (two_mul_choose_two_add (α a)).symm
  have hm := two_mul_choose_two_add m; exact Nat.eq_sub_of_add_eq (by omega)

/-- **Regularity Theorem (`§6.1`)**: `J(m; \alpha)` is regular of degree `d_\alpha`. -/
theorem isRegularOfDegree_multicoloredJohnsonGraph {m n : ℕ} (α : Fin n → ℕ) :
    (multicoloredJohnsonGraph (m := m) α).IsRegularOfDegree (degreeAlpha α) := by
  intro u
  have hnf : (multicoloredJohnsonGraph (m := m) α).neighborFinset u =
      Finset.univ.filter ((multicoloredJohnsonGraph (m := m) α).Adj u) := by ext v; simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]
  let P : Finset (Fin m × Fin m) := Finset.univ.filter fun p : Fin m × Fin m => u.1 p.1 < u.1 p.2
  have hbij : (Finset.univ.filter ((multicoloredJohnsonGraph (m := m) α).Adj u)).card = P.card :=
    (Finset.card_bij (fun p _ => (⟨u.1 ∘ ⇑(Equiv.swap p.1 p.2),
        (wordProfile_comp_perm u.1 (Equiv.swap p.1 p.2)).trans u.2⟩ : MultisliceVertex m n α))
      (fun p hp => by
        have hlt : u.1 p.1 < u.1 p.2 := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (multicoloredJohnsonGraph_adj α u _).mpr
          ⟨p.1, p.2, fun h => lt_irrefl _ (h ▸ hlt), hlt.ne, rfl⟩⟩)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have hlt₁ : u.1 p₁.1 < u.1 p₁.2 := (Finset.mem_filter.mp hp₁).2
        have hlt₂ : u.1 p₂.1 < u.1 p₂.2 := (Finset.mem_filter.mp hp₂).2
        have hne₁ : p₁.1 ≠ p₁.2 := fun h => lt_irrefl _ (h ▸ hlt₁)
        have hswap : Equiv.swap p₁.1 p₁.2 = Equiv.swap p₂.1 p₂.2 :=
          (existsUnique_isSwap_of_multicoloredJohnsonGraph_adj
            ((multicoloredJohnsonGraph_adj α u _).mpr ⟨p₁.1, p₁.2, hne₁, hlt₁.ne, rfl⟩)).unique
            ⟨Equiv.Perm.swap_isSwap_iff.mpr hne₁, rfl⟩
            ⟨Equiv.Perm.swap_isSwap_iff.mpr (fun h => lt_irrefl _ (h ▸ hlt₂)),
              congrArg Subtype.val heq⟩
        have hp1 : Equiv.swap p₂.1 p₂.2 p₁.1 = p₁.2 := by rw [← hswap, Equiv.swap_apply_left]
        by_cases h1 : p₁.1 = p₂.1
        · exact Prod.ext h1 (hp1.symm.trans (by rw [h1, Equiv.swap_apply_left]))
        · by_cases h2 : p₁.1 = p₂.2
          · exact False.elim (lt_asymm hlt₁
              (h2 ▸ (hp1.symm.trans (by rw [h2, Equiv.swap_apply_right])) ▸ hlt₂))
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hp1; exact False.elim (hne₁ hp1))
      (fun v hv => by
        obtain ⟨s, t, _, hne, hv_eq⟩ :=
          (multicoloredJohnsonGraph_adj α u v).mp (Finset.mem_filter.mp hv).2
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact ⟨(s, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Subtype.ext hv_eq.symm⟩
        · exact ⟨(t, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            Subtype.ext (by rw [hv_eq, Equiv.swap_comm])⟩)).symm
  rw [hbij]
  let fib : Fin n → Finset (Fin m) := fun a => Finset.univ.filter fun i : Fin m => u.1 i = a
  let Q := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  have hpart : P = Q.biUnion fun p => fib p.1 ×ˢ fib p.2 := by
    ext ⟨s, t⟩; simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, fib]
    exact ⟨fun h => ⟨(u.1 s, u.1 t), h, rfl, rfl⟩, fun ⟨_, hab, h1, h2⟩ => h1 ▸ h2 ▸ hab⟩
  rw [hpart, Finset.card_biUnion]
  · rw [Finset.sum_filter, degreeAlpha_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, show (Finset.univ.filter fun b => a < b) = Finset.Ioi a from
      by ext b; simp]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_product,
      show (fib a).card = α a from by rw [← wordProfile_def, congrFun u.2 a],
      show (fib b).card = α b from by rw [← wordProfile_def, congrFun u.2 b]]
  · intro p₁ _ p₂ _ hp; rw [Function.onFun, Finset.disjoint_left]; rintro ⟨s, t⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, fib] at h1 h2
    exact hp (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))

end VerticesAndValency

/-! ### 2. Connectivity (`§6.2`) -/

section Connectivity

/-- If at most one coordinate of `\alpha` is positive, `MultisliceVertex m n \alpha` has at most
one element. -/
theorem subsingleton_multisliceVertex_of_atMostOnePos {m n : ℕ} {α : Fin n → ℕ}
    (h1 : ∀ a b : Fin n, 0 < α a → 0 < α b → a = b) :
    Subsingleton (MultisliceVertex m n α) := by
  refine ⟨fun u v => Subtype.ext (funext fun i => h1 _ _ ?_ ?_)⟩
  · rw [← congrFun u.2 (u.1 i), wordProfile_def]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · rw [← congrFun v.2 (v.1 i), wordProfile_def]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Trivial connectivity in the one-color case (`§6.2`). -/
theorem connected_multicoloredJohnsonGraph_of_atMostOnePos {m n : ℕ} {α : Fin n → ℕ}
    (hα : ∑ a : Fin n, α a = m) (h1 : ∀ a b : Fin n, 0 < α a → 0 < α b → a = b) :
    (multicoloredJohnsonGraph (m := m) α).Connected :=
  have : Subsingleton (MultisliceVertex m n α) := subsingleton_multisliceVertex_of_atMostOnePos h1
  { preconnected := fun u v => Subsingleton.elim u v ▸ SimpleGraph.Reachable.refl u
    nonempty := ⟨canonicalWord α hα⟩ }

/-- Any two words of the same profile `α` are connected in `J(m; α)` by Hamming-distance
induction. -/
theorem preconnected_multicoloredJohnsonGraph {m n : ℕ} (α : Fin n → ℕ) :
    (multicoloredJohnsonGraph (m := m) α).Preconnected := by
  have hind : ∀ k : ℕ, ∀ u v : MultisliceVertex m n α,
      (Finset.univ.filter fun i : Fin m => u.1 i ≠ v.1 i).card = k →
        (multicoloredJohnsonGraph (m := m) α).Reachable u v := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u v hk; by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl u
      · have hne : (Finset.univ.filter fun i : Fin m => u.1 i ≠ v.1 i).Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at he
          exact huv (Subtype.ext (funext fun i => not_not.mp (he (Finset.mem_univ i))))
        obtain ⟨s, hs⟩ := hne; have hs_ne : u.1 s ≠ v.1 s := (Finset.mem_filter.mp hs).2
        have ht_ex : ∃ t : Fin m, u.1 t = v.1 s ∧ v.1 t ≠ v.1 s := by
          by_contra hno; push Not at hno
          have hsub : (Finset.univ.filter fun i : Fin m => u.1 i = v.1 s) ⊂
              (Finset.univ.filter fun i : Fin m => v.1 i = v.1 s) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
                fun hm => hs_ne (Finset.mem_filter.mp hm).2⟩
            · exact fun i hi => Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hno i (Finset.mem_filter.mp hi).2⟩
          have hc := Finset.card_lt_card hsub
          rw [← wordProfile_def, ← wordProfile_def, u.2, v.2] at hc; exact lt_irrefl _ hc
        obtain ⟨t, htu, htv⟩ := ht_ex
        let u' : MultisliceVertex m n α :=
          ⟨u.1 ∘ ⇑(Equiv.swap s t), (wordProfile_comp_perm u.1 (Equiv.swap s t)).trans u.2⟩
        have hadj : (multicoloredJohnsonGraph α).Adj u u' :=
          (multicoloredJohnsonGraph_adj α u u').mpr
            ⟨s, t, fun h => hs_ne ((congrArg u.1 h).trans htu), fun h => hs_ne (h.trans htu), rfl⟩
        have hssub : (Finset.univ.filter fun i : Fin m => u'.1 i ≠ v.1 i) ⊂
            (Finset.univ.filter fun i : Fin m => u.1 i ≠ v.1 i) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨s, hs, fun hm =>
              (Finset.mem_filter.mp hm).2 (by simp [u', Equiv.swap_apply_left, htu])⟩
          · intro i hi; rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩
            rcases eq_or_ne i s with rfl | his
            · exact hs_ne
            · rcases eq_or_ne i t with rfl | hit
              · exact fun h => htv (h ▸ htu)
              · simpa [u', Equiv.swap_apply_of_ne_of_ne his hit] using hi.2
        exact hadj.reachable.trans (ih _ (hk ▸ Finset.card_lt_card hssub) u' v rfl)
  exact fun u v => hind _ u v rfl

/-- **Connectivity Theorem (`§6.2`)**: whenever `\sum_a \alpha_a = m` (in particular, when at
least two coordinates of `\alpha` are positive), `J(m; \alpha)` is connected. -/
theorem connected_multicoloredJohnsonGraph {m n : ℕ} {α : Fin n → ℕ} (hα : ∑ a, α a = m) :
    (multicoloredJohnsonGraph (m := m) α).Connected :=
  { preconnected := preconnected_multicoloredJohnsonGraph α, nonempty := ⟨canonicalWord α hα⟩ }

end Connectivity

/-! ### 3. The Hoffman Bound (`§6.3`) -/

section HoffmanBound

private noncomputable def casimirReal (n : ℕ) {m : ℕ} (lam : m.Partition) : ℝ :=
  ∑ a : Fin n, ((YoungDiagram.ofPartition lam).rowLen a.1 : ℝ) *
    (((YoungDiagram.ofPartition lam).rowLen a.1 : ℝ) + (n : ℝ) - 1 - 2 * (a : ℝ))

/-- Every eigenvalue `\theta_{\lambda,\alpha}` of `A_\alpha` is real. -/
theorem johnsonEigenvalue_im_eq_zero {m n : ℕ} (lam : m.Partition) (α : Fin n → ℕ) :
    (johnsonEigenvalue lam α).im = 0 := by
  let r : ℝ := (1 / 2 : ℝ) *
    (casimirReal n lam - (∑ a : Fin n, (α a : ℝ) ^ 2) - ((n : ℝ) - 1) * (m : ℝ))
  have heq : johnsonEigenvalue lam α = (r : ℂ) := by
    rw [johnsonEigenvalue_def, casimirEigenvaluePartition_def, casimirEigenvalue_def]
    dsimp only [r, casimirReal]; push_cast; rfl
  rw [heq, Complex.ofReal_im]

private lemma ofReal_re_johnsonEigenvalue {m n : ℕ} (lam : m.Partition) (α : Fin n → ℕ) :
    ((johnsonEigenvalue lam α).re : ℂ) = johnsonEigenvalue lam α :=
  Complex.ext rfl (johnsonEigenvalue_im_eq_zero lam α).symm

/-- When `\alpha` has at least two positive coordinates, `d_\alpha > 0`. -/
theorem degreeAlpha_pos_of_exists_pos {n : ℕ} {α : Fin n → ℕ}
    (hpos : ∃ a b : Fin n, a ≠ b ∧ 0 < α a ∧ 0 < α b) : 0 < degreeAlpha α := by
  obtain ⟨a, b, hab, ha, hb⟩ := hpos; rw [degreeAlpha_def]
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨a, Finset.mem_univ a,
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨b, Finset.mem_Ioi.mpr hlt, Nat.mul_pos ha hb⟩⟩
  · exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨b, Finset.mem_univ b,
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨a, Finset.mem_Ioi.mpr hlt, Nat.mul_pos hb ha⟩⟩

/-- When `\sum_a \alpha_a = m`, `MultisliceVertex m n \alpha` is nonempty. -/
theorem nonempty_multisliceVertex {m n : ℕ} {α : Fin n → ℕ} (hα : ∑ a, α a = m) :
    Nonempty (MultisliceVertex m n α) := ⟨canonicalWord α hα⟩

/-- Action of `adjOp m \alpha` in `weightSubspaceBasis m \alpha` matches
`((multicoloredJohnsonGraph \alpha).adjMatrix \mathbb{R}).map Complex.ofReal`. -/
theorem adjOp_sum_weightSubspaceBasis {m n : ℕ} (α : Fin n → ℕ)
    (z : MultisliceVertex m n α → ℂ) :
    adjOp m α (∑ u : MultisliceVertex m n α, z u • weightSubspaceBasis m α u) =
      ∑ v : MultisliceVertex m n α,
        (((multicoloredJohnsonGraph (m := m) α).adjMatrix ℝ).map Complex.ofReal *ᵥ z) v •
          weightSubspaceBasis m α v := by
  rw [map_sum]; simp_rw [map_smul, adjOp_weightSubspaceBasis, Finset.smul_sum]
  have h1 : ∀ u : MultisliceVertex m n α,
      (∑ v ∈ Finset.univ.filter ((multicoloredJohnsonGraph (m := m) α).Adj u),
        z u • weightSubspaceBasis m α v) =
      ∑ v : MultisliceVertex m n α,
        (if (multicoloredJohnsonGraph (m := m) α).Adj v u then z u else 0) •
          weightSubspaceBasis m α v := fun u => by
    simp_rw [ite_smul, zero_smul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact SimpleGraph.adj_comm _ u v
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_smul]; congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, SimpleGraph.adjMatrix_apply]
  refine Finset.sum_congr rfl fun u _ => ?_; split_ifs <;> simp

/-- Finite set of real eigenvalues `\theta_{\lambda,\alpha}` (`§6.3`). -/
noncomputable def johnsonRealEigenvalues {m n : ℕ} (α : Fin n → ℕ) : Finset ℝ :=
  (Finset.univ.filter fun lam : m.Partition =>
    (YoungDiagram.ofPartition lam).colLen 0 ≤ n ∧
      TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition lam)
        (fun i => if hi : i < n then α ⟨i, hi⟩ else 0) ≠ 0).image
    fun lam => (johnsonEigenvalue lam α).re

theorem johnsonRealEigenvalues_def {m n : ℕ} (α : Fin n → ℕ) :
    johnsonRealEigenvalues (m := m) α =
      (Finset.univ.filter fun lam : m.Partition =>
        (YoungDiagram.ofPartition lam).colLen 0 ≤ n ∧
          TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition lam)
            (fun i => if hi : i < n then α ⟨i, hi⟩ else 0) ≠ 0).image
        fun lam => (johnsonEigenvalue lam α).re := (rfl)

theorem mem_johnsonRealEigenvalues_iff {m n : ℕ} {α : Fin n → ℕ} {r : ℝ} :
    r ∈ johnsonRealEigenvalues (m := m) α ↔
      ∃ lam : m.Partition,
        (YoungDiagram.ofPartition lam).colLen 0 ≤ n ∧
          TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition lam)
            (fun i => if hi : i < n then α ⟨i, hi⟩ else 0) ≠ 0 ∧
          (johnsonEigenvalue lam α).re = r := by
  rw [johnsonRealEigenvalues_def, Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

private lemma colLen_le_of_diagramKostkaNumber_ne_zero {n : ℕ} {μ : YoungDiagram}
    {α : Fin n → ℕ}
    (h : TauCeti.diagramKostkaNumber μ (fun i => if hi : i < n then α ⟨i, hi⟩ else 0) ≠ 0) :
    μ.colLen 0 ≤ n := by
  obtain ⟨T, hT⟩ := TauCeti.diagramKostkaNumber_ne_zero_iff.mp h; by_contra hgt
  have hmem : (n, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hgt)
  have hle : n ≤ T n 0 := SemistandardYoungTableau.le_entry T hmem
  have hpos : 0 < SemistandardYoungTableau.content T (T n 0) := by
    rw [SemistandardYoungTableau.content_apply]
    exact Finset.card_pos.mpr ⟨(n, 0), Finset.mem_filter.mpr
      ⟨(YoungDiagram.mem_cells _).mpr hmem, rfl⟩⟩
  rw [congrFun hT (T n 0)] at hpos; split_ifs at hpos with hlt <;> omega

private lemma eigenvalues₀_mem_johnsonRealEigenvalues {m n : ℕ} {α : Fin n → ℕ}
    (hα : ∑ a, α a = m) (i : Fin (Fintype.card (MultisliceVertex m n α))) :
    let hA := Matrix.isHermitian_iff_isSymm.mpr
      ((multicoloredJohnsonGraph (m := m) α).isSymm_adjMatrix (α := ℝ))
    hA.eigenvalues₀ i ∈ johnsonRealEigenvalues (m := m) α := by
  intro hA; have : Nonempty (MultisliceVertex m n α) := nonempty_multisliceVertex hα
  let G := multicoloredJohnsonGraph (m := m) α
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (MultisliceVertex m n α)))
  let x : MultisliceVertex m n α → ℝ := hA.eigenvectorBasis (e i)
  have hx : x ≠ 0 := fun h0 =>
    hA.eigenvectorBasis.orthonormal.ne_zero (e i) (PiLp.ext fun u => congrFun h0 u)
  have heig : G.adjMatrix ℝ *ᵥ x = hA.eigenvalues₀ i • x := by
    simpa [Matrix.IsHermitian.eigenvalues, e] using hA.mulVec_eigenvectorBasis (e i)
  let z : MultisliceVertex m n α → ℂ := fun u => (x u : ℂ)
  let y : weightSubspace m α := ∑ u, z u • weightSubspaceBasis m α u
  have hy_ne : y ≠ 0 := fun h0 => hx (funext fun u => Complex.ofReal_eq_zero.mp
    (linearIndependent_iff'.mp (weightSubspaceBasis m α).linearIndependent Finset.univ z h0
      u (Finset.mem_univ u)))
  have hadj_mul : (G.adjMatrix ℝ).map Complex.ofReal *ᵥ z = (hA.eigenvalues₀ i : ℂ) • z := by
    ext v; have hv := congrFun heig v
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hv ⊢
    calc ∑ u, ((G.adjMatrix ℝ v u : ℝ) : ℂ) * (x u : ℂ)
        = ((∑ u, G.adjMatrix ℝ v u * x u : ℝ) : ℂ) := by push_cast; rfl
      _ = (hA.eigenvalues₀ i : ℂ) * (x v : ℂ) := by rw [hv]; push_cast; rfl
  have heig_y : adjOp m α y = (hA.eigenvalues₀ i : ℂ) • y := by
    dsimp only [y]; rw [adjOp_sum_weightSubspaceBasis, hadj_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [Pi.smul_apply, smul_eq_mul, smul_smul]
  have hfin_pos : 0 < Module.finrank ℂ
      (Module.End.eigenspace (R := ℂ) (adjOp m α) (hA.eigenvalues₀ i : ℂ)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨y, Module.End.mem_eigenspace_iff.mpr heig_y⟩, fun h0 => hy_ne (congrArg Subtype.val h0)⟩
  rw [finrank_eigenspace_adjOp m α hα] at hfin_pos
  obtain ⟨lam, hlam_mem, hterm_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfin_pos.ne'
  have hk := (Nat.mul_ne_zero_iff.mp hterm_pos).1
  exact mem_johnsonRealEigenvalues_iff.mpr ⟨lam, colLen_le_of_diagramKostkaNumber_ne_zero hk, hk,
    by rw [(Finset.mem_filter.mp hlam_mem).2, Complex.ofReal_re]⟩

private lemma le_of_adjMatrix_mulVec_eq_smul {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : x ≠ 0) {r : ℝ}
    (heig : G.adjMatrix ℝ *ᵥ x = r • x) :
    let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
    hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ r := by
  intro hA; let xL : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hxL : xL ≠ 0 := fun h0 =>
    hx (funext fun v => congrArg (fun z : EuclideanSpace ℝ V => z v) h0)
  have hrepr_ne : ∃ j : V, hA.eigenvectorBasis.repr xL j ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact hxL (hA.eigenvectorBasis.repr.injective (PiLp.ext fun j => by simp [hzero j]))
  obtain ⟨j, hj⟩ := hrepr_ne; let A := G.adjMatrix ℝ
  have hleft : ⟪Matrix.toEuclideanLin A xL, hA.eigenvectorBasis j⟫_ℝ =
      r * ⟪xL, hA.eigenvectorBasis j⟫_ℝ := by
    rw [show Matrix.toEuclideanLin A xL = r • xL from
      PiLp.ext fun v => by rw [Matrix.toLpLin_apply]; exact congrFun heig v, real_inner_smul_left]
  have hright : ⟪Matrix.toEuclideanLin A xL, hA.eigenvectorBasis j⟫_ℝ =
      hA.eigenvalues j * ⟪xL, hA.eigenvectorBasis j⟫_ℝ := by
    have hcomm : ⟪Matrix.toEuclideanLin A xL, hA.eigenvectorBasis j⟫_ℝ =
        ⟪xL, Matrix.toEuclideanLin A (hA.eigenvectorBasis j)⟫_ℝ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
      rw [dotProduct_comm _ xL.ofLp, (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm]
    rw [hcomm, show Matrix.toEuclideanLin A (hA.eigenvectorBasis j) =
        hA.eigenvalues j • hA.eigenvectorBasis j from PiLp.ext fun v => by
      rw [Matrix.toLpLin_apply]; exact congrFun (hA.mulVec_eigenvectorBasis j) v,
      real_inner_smul_right]
  have hr_eq : r = hA.eigenvalues j := mul_right_cancel₀
    (by rwa [real_inner_comm, ← hA.eigenvectorBasis.repr_apply_apply]) (hleft.symm.trans hright)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [hr_eq, show hA.eigenvalues j = hA.eigenvalues₀ (e.symm j) from by
    simp [Matrix.IsHermitian.eigenvalues, e]]
  exact hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm j).is_lt)

/-- Under `\sum_a \alpha_a = m`, `johnsonRealEigenvalues \alpha` is nonempty. -/
theorem johnsonRealEigenvalues_nonempty {m n : ℕ} {α : Fin n → ℕ} (hα : ∑ a, α a = m) :
    (johnsonRealEigenvalues (m := m) α).Nonempty :=
  have : Nonempty (MultisliceVertex m n α) := nonempty_multisliceVertex hα
  ⟨_, eigenvalues₀_mem_johnsonRealEigenvalues hα ⟨0, Fintype.card_pos⟩⟩

/-- Smallest eigenvalue `\theta_{\min}` of `J(m; \alpha)` (`§6.3`). -/
noncomputable def thetaMin {m n : ℕ} (α : Fin n → ℕ) (hα : ∑ a, α a = m) : ℝ :=
  (johnsonRealEigenvalues (m := m) α).min' (johnsonRealEigenvalues_nonempty hα)

theorem thetaMin_def {m n : ℕ} (α : Fin n → ℕ) (hα : ∑ a, α a = m) :
    thetaMin α hα =
      (johnsonRealEigenvalues (m := m) α).min' (johnsonRealEigenvalues_nonempty hα) := (rfl)

/-- Identification of `\theta_{\min}` with `d_\alpha` times the least normalized eigenvalue
(`§6.3`). -/
theorem degreeAlpha_mul_minNormEig_eq_thetaMin {m n : ℕ} (α : Fin n → ℕ)
    (hα : ∑ a, α a = m) (hpos : ∃ a b : Fin n, a ≠ b ∧ 0 < α a ∧ 0 < α b) :
    (degreeAlpha α : ℝ) *
        ((multicoloredJohnsonGraph (m := m) α).isHermitian_normAdjMatrix
          (degreeAlpha α)).eigenvalues₀
          ⟨Fintype.card (MultisliceVertex m n α) - 1,
            Nat.sub_lt (Fintype.card_pos_iff.mpr (nonempty_multisliceVertex hα)) Nat.one_pos⟩ =
      thetaMin α hα := by
  have : Nonempty (MultisliceVertex m n α) := nonempty_multisliceVertex hα
  let G := multicoloredJohnsonGraph (m := m) α
  let last : Fin (Fintype.card (MultisliceVertex m n α)) :=
    ⟨Fintype.card (MultisliceVertex m n α) - 1,
      Nat.sub_lt (Fintype.card_pos_iff.mpr (nonempty_multisliceVertex hα)) Nat.one_pos⟩
  have hd_pos : 0 < (degreeAlpha α : ℝ) := Nat.cast_pos.mpr (degreeAlpha_pos_of_exists_pos hpos)
  change (degreeAlpha α : ℝ) * (G.isHermitian_normAdjMatrix (degreeAlpha α)).eigenvalues₀ last =
    thetaMin α hα
  rw [SimpleGraph.eigenvalues₀_normAdjMatrix_eq G hd_pos last, mul_div_cancel₀ _ hd_pos.ne',
    thetaMin_def]
  refine le_antisymm (Finset.le_min' _ _ _ fun r hr => ?_)
    (Finset.min'_le _ _ (eigenvalues₀_mem_johnsonRealEigenvalues hα last))
  obtain ⟨lam, _, hkostka, rfl⟩ := mem_johnsonRealEigenvalues_iff.mp hr
  have hfin_pos : 0 < Module.finrank ℂ (schurWeylWeightBlock (n := n) m α lam) := by
    rw [finrank_schurWeylWeightBlock]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hkostka) (TauCeti.finrank_spechtModule_pos lam)
  obtain ⟨⟨y, hy_mem⟩, hy_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hfin_pos
  have hy_ne' : y ≠ 0 := fun h0 => hy_ne (Subtype.ext h0)
  have heig_y : adjOp m α y = ((johnsonEigenvalue lam α).re : ℂ) • y := by
    rw [spectrum_schurWeylWeightBlock m α hα lam hy_mem, ofReal_re_johnsonEigenvalue]
  let B := weightSubspaceBasis (n := n) m α; let c : MultisliceVertex m n α → ℂ := B.repr y
  have hy_sum : y = ∑ u, c u • B u := (B.sum_repr y).symm
  have hc_ne : c ≠ 0 := fun h0 => hy_ne' (by rw [hy_sum]; simp [h0])
  have heig_sum : (∑ v, ((G.adjMatrix ℝ).map Complex.ofReal *ᵥ c) v • B v) =
      ∑ v, (((johnsonEigenvalue lam α).re : ℂ) * c v) • B v := by
    rw [← adjOp_sum_weightSubspaceBasis, ← hy_sum, heig_y, hy_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [smul_smul]
  have hcoord : ∀ v, ((G.adjMatrix ℝ).map Complex.ofReal *ᵥ c) v =
      ((johnsonEigenvalue lam α).re : ℂ) * c v := fun v => sub_eq_zero.mp
    (linearIndependent_iff'.mp B.linearIndependent Finset.univ
      (fun w => ((G.adjMatrix ℝ).map Complex.ofReal *ᵥ c) w -
        ((johnsonEigenvalue lam α).re : ℂ) * c w)
      (by simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact heig_sum)
      v (Finset.mem_univ v))
  let x_re : MultisliceVertex m n α → ℝ := fun u => (c u).re
  let x_im : MultisliceVertex m n α → ℝ := fun u => (c u).im
  have hre_eig : G.adjMatrix ℝ *ᵥ x_re = (johnsonEigenvalue lam α).re • x_re := by
    ext v; simpa [Matrix.mulVec, dotProduct, x_re] using congrArg Complex.re (hcoord v)
  have him_eig : G.adjMatrix ℝ *ᵥ x_im = (johnsonEigenvalue lam α).re • x_im := by
    ext v; simpa [Matrix.mulVec, dotProduct, x_im] using congrArg Complex.im (hcoord v)
  by_cases hre0 : x_re ≠ 0
  · exact le_of_adjMatrix_mulVec_eq_smul G hre0 hre_eig
  · exact le_of_adjMatrix_mulVec_eq_smul G (fun him_eq => hc_ne (funext fun u =>
      Complex.ext (congrFun (not_not.mp hre0) u) (congrFun him_eq u))) him_eig

/-- When `\alpha` has at least two positive coordinates, `\theta_{\min} < 0` (`§6.3`). -/
theorem thetaMin_neg {m n : ℕ} (α : Fin n → ℕ) (hα : ∑ a, α a = m)
    (hpos : ∃ a b : Fin n, a ≠ b ∧ 0 < α a ∧ 0 < α b) : thetaMin α hα < 0 := by
  have : Nonempty (MultisliceVertex m n α) := nonempty_multisliceVertex hα
  have hd_pos := degreeAlpha_pos_of_exists_pos hpos
  have hnorm_lt := (multicoloredJohnsonGraph (m := m) α).eigenvalues₀_last_normAdjMatrix_lt_zero
    (isRegularOfDegree_multicoloredJohnsonGraph α) hd_pos
  rw [← degreeAlpha_mul_minNormEig_eq_thetaMin α hα hpos]
  exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hd_pos) hnorm_lt

/-- **Theorem `\label{thm:hoffman}` (`\eqref{eq:hoffman}`)**: for every independent set
`S \subseteq V(J(m; \alpha))`,
`|S| \le v_\alpha (-\theta_{\min}) / (d_\alpha - \theta_{\min})`. -/
theorem hoffman_bound_multicoloredJohnsonGraph {m n : ℕ} (α : Fin n → ℕ)
    (hα : ∑ a, α a = m) (hpos : ∃ a b : Fin n, a ≠ b ∧ 0 < α a ∧ 0 < α b)
    {S : Finset (MultisliceVertex m n α)}
    (hS : (multicoloredJohnsonGraph (m := m) α).IsIndepSet (S : Set _)) :
    (S.card : ℝ) ≤ (Fintype.card (MultisliceVertex m n α) : ℝ) * (-thetaMin α hα) /
      ((degreeAlpha α : ℝ) - thetaMin α hα) := by
  have : Nonempty (MultisliceVertex m n α) := nonempty_multisliceVertex hα
  have hd_pos_nat := degreeAlpha_pos_of_exists_pos hpos
  have hd_pos : (0 : ℝ) < degreeAlpha α := Nat.cast_pos.mpr hd_pos_nat
  have hmul := (multicoloredJohnsonGraph (m := m) α).hoffman_indep_card_mul_le
    (isRegularOfDegree_multicoloredJohnsonGraph α) hd_pos_nat hS
  have hθ := degreeAlpha_mul_minNormEig_eq_thetaMin α hα hpos
  have hθ_neg : thetaMin α hα < 0 := thetaMin_neg α hα hpos
  refine (le_div_iff₀ (by linarith)).mpr ?_
  have hmul' := mul_le_mul_of_nonneg_right hmul hd_pos.le; nlinarith [hθ]

/-- Two-state eigenvalue step (`n = 2`, `\alpha = (m - k, k)`):
`\theta_{j+1} - \theta_j = 2j - m` (`§6.3`). -/
theorem johnsonEigenvalue_twoRow_step (m k j : ℕ) (hk : k ≤ m) (hj : j + 1 ≤ min k (m - k)) :
    johnsonEigenvalue (Nat.Partition.twoRow m (j + 1) (by omega)) (![m - k, k] : Fin 2 → ℕ) -
        johnsonEigenvalue (Nat.Partition.twoRow m j (by omega)) (![m - k, k] : Fin 2 → ℕ) =
      2 * (j : ℂ) - (m : ℂ) := by
  rw [johnsonEigenvalue_twoRow m k (j + 1) hk hj,
    johnsonEigenvalue_twoRow m k j hk (Nat.le_of_succ_le hj)]
  push_cast; ring

private noncomputable def twoStateWitnessTableau (m k : ℕ) (hk : k ≤ m) :
    SemistandardYoungTableau (YoungDiagram.ofPartition
      (Nat.Partition.twoRow m (min k (m - k)) (by omega))) where
  entry i c := if (i, c) ∈ YoungDiagram.ofPartition (Nat.Partition.twoRow m (min k (m - k))
      (by omega)) then (if i = 0 ∧ c < m - k then 0 else 1) else 0
  row_weak' {i j₁ j₂} _ hj₂ := by simp only [hj₂, ↓reduceIte]; split_ifs <;> omega
  col_strict' {i₁ i₂ j} hlt hi₂ := by
    have hi₂_lt : i₂ < 2 := by
      by_contra hge
      have h0 := YoungDiagram.rowLen_eq_zero_of_colLen_le
        ((YoungDiagram.colLen_zero_ofPartition_twoRow_le m (min k (m - k)) (by omega)).trans
          (not_lt.mp hge))
      exact Nat.not_lt_zero j (h0 ▸ YoungDiagram.mem_iff_lt_rowLen.mp hi₂)
    obtain ⟨rfl, rfl⟩ : i₂ = 1 ∧ i₁ = 0 := by omega
    have hj_lt := YoungDiagram.mem_iff_lt_rowLen.mp hi₂
    rw [YoungDiagram.rowLen_ofPartition_twoRow_one] at hj_lt
    simp [hi₂, lt_of_lt_of_le hj_lt (min_le_right k (m - k))]
  zeros' {_ _} hnot := by simp [hnot]

private lemma content_twoStateWitnessTableau (m k : ℕ) (hk : k ≤ m) :
    ⇑(SemistandardYoungTableau.content (twoStateWitnessTableau m k hk)) =
      fun i => if hi : i < 2 then (![m - k, k] : Fin 2 → ℕ) ⟨i, hi⟩ else 0 := by
  let μ := YoungDiagram.ofPartition (Nat.Partition.twoRow m (min k (m - k)) (by omega))
  let T := twoStateWitnessTableau m k hk
  have hlt2 : ∀ c ∈ μ.cells, T c.1 c.2 < 2 := fun c hc => by
    have hmem : c ∈ μ := (YoungDiagram.mem_cells _).mp hc
    change (if c ∈ μ then (if c.1 = 0 ∧ c.2 < m - k then 0 else 1) else 0) < 2
    simp only [hmem, ↓reduceIte]; split_ifs <;> omega
  have hc0 : SemistandardYoungTableau.content T 0 = m - k := by
    rw [SemistandardYoungTableau.content_apply]
    have hfilt : (μ.cells.filter fun c => T c.1 c.2 = 0) =
        (Finset.range (m - k)).image (0, ·) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨hab, hv⟩ => ?_, fun ⟨b, hb, hmk⟩ => ?_⟩
      · change (if (a, b) ∈ μ then (if a = 0 ∧ b < m - k then 0 else 1) else 0) = 0 at hv
        simp only [hab, ↓reduceIte] at hv; split_ifs at hv with h0; exact ⟨b, h0.2, h0.1 ▸ rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk.symm
        have hm : (0, b) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]
              exact lt_of_lt_of_le hb (Nat.sub_le_sub_left (min_le_left k (m - k)) m))
        refine ⟨hm, ?_⟩
        change (if (0, b) ∈ μ then (if 0 = 0 ∧ b < m - k then 0 else 1) else 0) = 0; simp [hm, hb]
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  have hsum : SemistandardYoungTableau.content T 0 + SemistandardYoungTableau.content T 1 = m := by
    have hs := SemistandardYoungTableau.sum_content_eq_card hlt2
    rwa [Finset.sum_range_succ, Finset.sum_range_one, YoungDiagram.card_ofPartition] at hs
  ext i; match i with
  | 0 => exact hc0
  | 1 => change SemistandardYoungTableau.content T 1 = k; rw [hc0] at hsum; omega
  | i + 2 =>
    rw [SemistandardYoungTableau.content_apply, Finset.card_eq_zero.mpr]
    · simp
    · rw [Finset.filter_eq_empty_iff]; intro c hc heq
      have hlt := hlt2 c hc; change T c.1 c.2 = i + 2 at heq; omega

/-- Two-state minimum eigenvalue: `\theta_{\min} = -\min(k, m - k)` for `\alpha = (m - k, k)`
(`§6.3`, valid for all `k ≤ m`). -/
theorem thetaMin_twoState {m k : ℕ} (hk : k ≤ m)
    (hα : ∑ a : Fin 2, (![m - k, k] : Fin 2 → ℕ) a = m := by simp; omega) :
    thetaMin (![m - k, k] : Fin 2 → ℕ) hα = -(min k (m - k) : ℝ) := by
  rw [thetaMin_def]
  have heig_r : (johnsonEigenvalue (Nat.Partition.twoRow m (min k (m - k)) (by omega))
      (![m - k, k] : Fin 2 → ℕ)).re = -(min k (m - k) : ℝ) := by
    rw [johnsonEigenvalue_twoRow m k (min k (m - k)) (by omega) le_rfl]
    rcases le_total k (m - k) with hle | hle
    · have hR : (k : ℝ) ≤ m - k := by
        linarith [show (k : ℝ) + k ≤ m from by exact_mod_cast (by omega : k + k ≤ m)]
      rw [min_eq_left hle]; simp [min_eq_left hR]
    · have hR : (m : ℝ) - k ≤ k := by
        linarith [show (m : ℝ) ≤ k + k from by exact_mod_cast (by omega : m ≤ k + k)]
      rw [min_eq_right hle]; simp [Complex.sub_re, Nat.cast_sub (by omega : k ≤ m), min_eq_right hR]
  refine le_antisymm (Finset.min'_le _ _ (mem_johnsonRealEigenvalues_iff.mpr
    ⟨Nat.Partition.twoRow m (min k (m - k)) (by omega),
      YoungDiagram.colLen_zero_ofPartition_twoRow_le m (min k (m - k)) (by omega),
      TauCeti.diagramKostkaNumber_ne_zero_iff.mpr
        ⟨twoStateWitnessTableau m k (by omega), content_twoStateWitnessTableau m k (by omega)⟩,
      heig_r⟩)) (Finset.le_min' _ _ _ fun θ hθ => ?_)
  obtain ⟨lam, hcol, hkostka, rfl⟩ := mem_johnsonRealEigenvalues_iff.mp hθ
  obtain ⟨T, hT⟩ := TauCeti.diagramKostkaNumber_ne_zero_iff.mp hkostka
  let j := (YoungDiagram.ofPartition lam).rowLen 1
  have hj_le_r : j ≤ min k (m - k) := by
    have hj_val : ∀ c < j, T 0 c = 0 ∧ T 1 c = 1 := fun c hc => by
      have hm1 : (1, c) ∈ YoungDiagram.ofPartition lam := YoungDiagram.mem_iff_lt_rowLen.mpr hc
      have h1_ge : 1 ≤ T 1 c := SemistandardYoungTableau.le_entry T hm1
      have h1_lt : T 1 c < 2 := by
        by_contra hge
        have hp' : 0 < SemistandardYoungTableau.content T (T 1 c) := by
          rw [SemistandardYoungTableau.content_apply]
          exact Finset.card_pos.mpr
            ⟨(1, c), Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hm1, rfl⟩⟩
        rw [congrFun hT (T 1 c)] at hp'; split_ifs at hp' <;> omega
      have h0_lt : T 0 c < T 1 c := T.col_strict (by decide : 0 < 1) hm1; exact ⟨by omega, by omega⟩
    have hcard : ∀ (row val : ℕ), (∀ c < j, (row, c) ∈ YoungDiagram.ofPartition lam ∧
        T row c = val) → j ≤ SemistandardYoungTableau.content T val := fun row val h => by
      rw [SemistandardYoungTableau.content_apply]
      have hsub : (Finset.range j).image (row, ·) ⊆
          (YoungDiagram.ofPartition lam).cells.filter fun c => T c.1 c.2 = val := fun c hc => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc; have hm := h b (Finset.mem_range.mp hb)
        exact Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hm.1, hm.2⟩
      simpa [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] using
        Finset.card_le_card hsub
    have h0 := hcard 0 0 fun c hc => ⟨(YoungDiagram.ofPartition lam).isLowerSet
      (Prod.mk_le_mk.mpr ⟨Nat.zero_le 1, le_rfl⟩) (YoungDiagram.mem_iff_lt_rowLen.mpr hc),
      (hj_val c hc).1⟩
    have h1 := hcard 1 1 fun c hc => ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hc, (hj_val c hc).2⟩
    rw [congrFun hT 0] at h0; rw [congrFun hT 1] at h1; exact le_min h1 h0
  have h01 : (YoungDiagram.ofPartition lam).rowLen 0 +
      (YoungDiagram.ofPartition lam).rowLen 1 = m := by
    have hs := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition lam) hcol
    rwa [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_one, eq_comm] at hs
  have hlam_eq : lam = Nat.Partition.twoRow m j (by
      have := (YoungDiagram.ofPartition lam).rowLen_anti 0 1 (Nat.zero_le 1); omega) := by
    apply YoungDiagram.ofPartition_injective; apply YoungDiagram.rowLen_injective; ext i
    rcases i with _ | _ | i
    · rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; dsimp [j]; omega
    · rw [YoungDiagram.rowLen_ofPartition_twoRow_one]
    · rw [YoungDiagram.rowLen_ofPartition_twoRow_add_two,
        YoungDiagram.rowLen_eq_zero_of_colLen_le (le_trans hcol (by omega))]
  rw [hlam_eq, johnsonEigenvalue_twoRow m k j (by omega) hj_le_r,
    show (((k : ℂ) - j) * ((m : ℂ) - k - j) - j).re =
      ((k : ℝ) - j) * ((m : ℝ) - k - j) - j by simp [Complex.sub_re, Complex.mul_re]]
  have hj_k : (j : ℝ) ≤ k := by exact_mod_cast le_trans hj_le_r (min_le_left k (m - k))
  have hj_mk : (j : ℝ) ≤ m - k := by
    linarith [show (j : ℝ) + k ≤ m from by
      exact_mod_cast (by have := le_trans hj_le_r (min_le_right k (m - k)); omega : j + k ≤ m)]
  have hj_min : (j : ℝ) ≤ min (k : ℝ) ((m : ℝ) - k) := le_min hj_k hj_mk
  nlinarith

end HoffmanBound

/-! ### 4. Worked Example `J(3; (1, 1, 1))` (`§6.4`) -/

section ExampleThreeOnes

private lemma sum_three_ones : ∑ a : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) a = 3 := by decide

private lemma two_pos_three_ones :
    ∃ a b : Fin 3, a ≠ b ∧ 0 < (![1, 1, 1] : Fin 3 → ℕ) a ∧ 0 < (![1, 1, 1] : Fin 3 → ℕ) b :=
  ⟨0, 1, by decide, by decide, by decide⟩

/-- Vertex count `v_{(1,1,1)} = 6` (`§6.4`). -/
theorem v_example_three_ones :
    Fintype.card (MultisliceVertex 3 3 (![1, 1, 1] : Fin 3 → ℕ)) = 6 := by
  rw [card_multisliceVertex sum_three_ones]; decide

/-- Degree `d_{(1,1,1)} = 3` (`§6.4`). -/
theorem d_example_three_ones : degreeAlpha (![1, 1, 1] : Fin 3 → ℕ) = 3 := by decide

private lemma casimir_three_aux (lam : (3 : ℕ).Partition) :
    casimirEigenvaluePartition 3 lam =
      ((YoungDiagram.ofPartition lam).rowLen 0 : ℂ) *
          (((YoungDiagram.ofPartition lam).rowLen 0 : ℂ) + 2) +
        ((YoungDiagram.ofPartition lam).rowLen 1 : ℂ) ^ 2 +
        ((YoungDiagram.ofPartition lam).rowLen 2 : ℂ) *
          (((YoungDiagram.ofPartition lam).rowLen 2 : ℂ) - 2) := by
  rw [casimirEigenvaluePartition_def, casimirEigenvalue_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring

private lemma rowLen_ofPartition_indiscrete_three (i : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)).rowLen i =
      if i = 0 then 3 else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, show (Nat.Partition.indiscrete 3).parts.sort (· ≥ ·) = [3]
    by rw [Nat.Partition.indiscrete_parts (by decide)]; simp]
  rcases i with _ | i <;> simp

private lemma sort_parts_ones_three :
    (TauCeti.Nat.Partition.ones 3).parts.sort (· ≥ ·) = [1, 1, 1] := by
  change _ = List.replicate 3 1
  refine List.eq_replicate_iff.mpr ⟨?_, fun x hx => ?_⟩
  · rw [Multiset.length_sort, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
  · have hm := (Multiset.mem_sort _).mp hx; rw [TauCeti.Nat.Partition.ones_parts] at hm
    exact Multiset.eq_of_mem_replicate hm

private lemma rowLen_ofPartition_ones_three (i : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)).rowLen i =
      if i < 3 then 1 else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_ones_three]; rcases i with _ | _ | _ | i <;> simp

private lemma three_ones_rowLen_ones :
    (fun i => if hi : i < 3 then (![1, 1, 1] : Fin 3 → ℕ) ⟨i, hi⟩ else 0) =
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)).rowLen := by
  ext i; rw [rowLen_ofPartition_ones_three]; split_ifs with hi
  · rcases i with _ | _ | _ | i <;> [rfl; rfl; rfl; omega]
  · rfl

private lemma partition_three_cases (μ : (3 : ℕ).Partition) :
    μ = Nat.Partition.indiscrete 3 ∨
      μ = Nat.Partition.twoRow 3 1 (by decide) ∨
      μ = TauCeti.Nat.Partition.ones 3 := by
  let l := μ.parts.sort (· ≥ ·)
  have hp : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hsum : l.sum = 3 := Nat.Partition.sum_sort_parts μ
  have hpos : ∀ x ∈ l, 0 < x := fun x hx => μ.parts_pos ((Multiset.mem_sort _).mp hx)
  have heq : ∀ q : (3 : ℕ).Partition, l = q.parts.sort (· ≥ ·) → μ = q :=
    fun _ h => Nat.Partition.sort_parts_injective h
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp at hsum
  · exact Or.inl (heq _ (by
      rw [show a = 3 from by simpa using hsum, Nat.Partition.indiscrete_parts (by decide)]; simp))
  · have := hpos a (by simp); have := hpos b (by simp)
    have hba : a ≥ b := (List.pairwise_cons.mp hp).1 b (by simp)
    have hsum2 : a + b = 3 := by simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; omega
    have hab : a = 2 ∧ b = 1 := by omega
    exact Or.inr (Or.inl (heq _ (by rw [hab.1, hab.2, Nat.Partition.sort_parts_twoRow]; simp)))
  · have := hpos a (by simp); have := hpos b (by simp); have := hpos c (by simp)
    have hsum3 : a + b + c = 3 := by
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; omega
    have habc : a = 1 ∧ b = 1 ∧ c = 1 := by omega
    exact Or.inr (Or.inr (heq _ (by rw [habc.1, habc.2.1, habc.2.2, ← sort_parts_ones_three])))
  · have := hpos a (by simp); have := hpos b (by simp)
    have := hpos c (by simp); have := hpos d (by simp)
    simp only [List.sum_cons] at hsum; omega

private lemma three_ones_casimir_and_eigs :
    (casimirEigenvaluePartition 3 (Nat.Partition.indiscrete 3) = 15 ∧
      johnsonEigenvalue (Nat.Partition.indiscrete 3) (![1, 1, 1] : Fin 3 → ℕ) = 3) ∧
    (casimirEigenvaluePartition 3 (Nat.Partition.twoRow 3 1 (by decide)) = 9 ∧
      johnsonEigenvalue (Nat.Partition.twoRow 3 1 (by decide)) (![1, 1, 1] : Fin 3 → ℕ) = 0) ∧
    (casimirEigenvaluePartition 3 (TauCeti.Nat.Partition.ones 3) = 3 ∧
      johnsonEigenvalue (TauCeti.Nat.Partition.ones 3) (![1, 1, 1] : Fin 3 → ℕ) = -3) := by
  have hc1 : casimirEigenvaluePartition 3 (Nat.Partition.indiscrete 3) = 15 := by
    rw [casimir_three_aux, rowLen_ofPartition_indiscrete_three 0,
      rowLen_ofPartition_indiscrete_three 1, rowLen_ofPartition_indiscrete_three 2]; norm_num
  have hc2 : casimirEigenvaluePartition 3 (Nat.Partition.twoRow 3 1 (by decide)) = 9 := by
    rw [casimir_three_aux, YoungDiagram.rowLen_ofPartition_twoRow_zero,
      YoungDiagram.rowLen_ofPartition_twoRow_one, YoungDiagram.rowLen_ofPartition_twoRow_add_two]
    norm_num
  have hc3 : casimirEigenvaluePartition 3 (TauCeti.Nat.Partition.ones 3) = 3 := by
    rw [casimir_three_aux, rowLen_ofPartition_ones_three 0, rowLen_ofPartition_ones_three 1,
      rowLen_ofPartition_ones_three 2]; norm_num
  refine ⟨⟨hc1, ?_⟩, ⟨hc2, ?_⟩, ⟨hc3, ?_⟩⟩ <;>
    (rw [johnsonEigenvalue_def]; first | rw [hc1] | rw [hc2] | rw [hc3]
     rw [Fin.sum_univ_three]; norm_num)

private lemma three_ones_eig_finrank (lam : (3 : ℕ).Partition) (θ : ℂ)
    (hθ : johnsonEigenvalue lam (![1, 1, 1] : Fin 3 → ℕ) = θ)
    (huniq : ∀ μ : (3 : ℕ).Partition,
      johnsonEigenvalue μ (![1, 1, 1] : Fin 3 → ℕ) = θ → μ = lam) :
    Module.finrank ℂ (Module.End.eigenspace (R := ℂ) (adjOp 3 (![1, 1, 1] : Fin 3 → ℕ)) θ) =
      Module.finrank ℂ (schurWeylWeightBlock (n := 3) 3 (![1, 1, 1] : Fin 3 → ℕ) lam) := by
  rw [finrank_eigenspace_adjOp 3 _ sum_three_ones θ, finrank_schurWeylWeightBlock]
  have hf : (Finset.univ.filter fun μ : (3 : ℕ).Partition =>
      johnsonEigenvalue μ (![1, 1, 1] : Fin 3 → ℕ) = θ) = {lam} := by
    ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq μ, fun h => h ▸ hθ⟩
  rw [hf, Finset.sum_singleton]

/-- Casimir eigenvalue, adjacency eigenvalue, and multiplicity `1` for `\lambda = (3)` on
`J(3; (1, 1, 1))` (`§6.4`). -/
theorem spectrum_three_ones_indiscrete :
    let lam : (3 : ℕ).Partition := Nat.Partition.indiscrete 3
    let α : Fin 3 → ℕ := ![1, 1, 1]
    casimirEigenvaluePartition 3 lam = 15 ∧
      johnsonEigenvalue lam α = 3 ∧
      Module.finrank ℂ (schurWeylWeightBlock (n := 3) 3 α lam) = 1 ∧
      Module.finrank ℂ (Module.End.eigenspace (R := ℂ) (adjOp 3 α) 3) = 1 := by
  intro lam α
  let w : ℕ → ℕ := fun i => if hi : i < 3 then α ⟨i, hi⟩ else 0
  have hα1 : ∀ j : Fin 3, α j = 1 := fun j => by fin_cases j <;> rfl
  have hcells : (YoungDiagram.ofPartition lam).cells = {(0, 0), (0, 1), (0, 2)} := by
    ext ⟨a, b⟩; rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_ofPartition_indiscrete_three]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; split_ifs <;> omega
  have hkostka : TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition lam) w = 1 := by
    rw [TauCeti.diagramKostkaNumber_def, Nat.card_eq_one_iff_unique]
    let T₀ : SemistandardYoungTableau (YoungDiagram.ofPartition lam) :=
      { entry := fun i j => if i = 0 ∧ j < 3 then j else 0
        row_weak' := fun {i j₁ j₂} _ hj₂ => by
          have hm := YoungDiagram.mem_iff_lt_rowLen.mp hj₂
          rw [rowLen_ofPartition_indiscrete_three] at hm
          split_ifs at hm <;> [split_ifs <;> omega; omega]
        col_strict' := fun {_ _ j} _ hi₂ => by
          have hm := YoungDiagram.mem_iff_lt_rowLen.mp hi₂
          rw [rowLen_ofPartition_indiscrete_three] at hm; split_ifs at hm <;> omega
        zeros' := fun {i j} hnot => by
          by_contra hne; apply hnot; rw [← YoungDiagram.mem_cells, hcells]
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          split_ifs at hne <;> omega }
    have hval : ∀ a b, T₀ a b = if a = 0 ∧ b < 3 then b else 0 := fun _ _ => rfl
    have hT₀_cont : ⇑(SemistandardYoungTableau.content T₀) = w := by
      ext i; rw [SemistandardYoungTableau.content_apply, hcells]
      rcases i with _ | _ | _ | i
      · simp_rw [hval]; dsimp [w, α]; decide
      · simp_rw [hval]; dsimp [w, α]; decide
      · simp_rw [hval]; dsimp [w, α]; decide
      · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c hc => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> simp [hval])]
        dsimp [w]; split_ifs <;> omega
    refine ⟨⟨fun T₁ T₂ => Subtype.ext (SemistandardYoungTableau.ext fun a b => ?_)⟩,
      ⟨⟨T₀, hT₀_cont⟩⟩⟩
    have huniq : ∀ T : SemistandardYoungTableau (YoungDiagram.ofPartition lam),
        ⇑(SemistandardYoungTableau.content T) = w → T a b = T₀ a b := fun T hT => by
      by_cases hab : (a, b) ∈ YoungDiagram.ofPartition lam
      · have hex : ∀ k < 3, T 0 0 = k ∨ T 0 1 = k ∨ T 0 2 = k := fun k hk => by
          have hp : 0 < ((YoungDiagram.ofPartition lam).cells.filter fun c =>
              T c.1 c.2 = k).card := by
            rw [← SemistandardYoungTableau.content_apply, congrFun hT k]; dsimp [w]; simp [hk, hα1]
          obtain ⟨c, hc⟩ := Finset.card_pos.mp hp
          simp only [Finset.mem_filter, hcells, Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc.1 with rfl | rfl | rfl <;>
            [exact Or.inl hc.2; exact Or.inr (Or.inl hc.2); exact Or.inr (Or.inr hc.2)]
        have h01 := T.row_weak (i := 0) (by decide : 0 < 1)
          ((YoungDiagram.mem_cells _).mp (by rw [hcells]; simp))
        have h12 := T.row_weak (i := 0) (by decide : 1 < 2)
          ((YoungDiagram.mem_cells _).mp (by rw [hcells]; simp))
        have h0 := hex 0 (by decide); have h1 := hex 1 (by decide); have h2 := hex 2 (by decide)
        have h02 : T 0 0 = 0 ∧ T 0 1 = 1 ∧ T 0 2 = 2 := by omega
        simp only [← YoungDiagram.mem_cells, hcells, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [hval, h02.1, h02.2.1, h02.2.2]
      · rw [T.zeros hab, T₀.zeros hab]
    exact (huniq T₁.1 T₁.2).trans (huniq T₂.1 T₂.2).symm
  have hblock : Module.finrank ℂ (schurWeylWeightBlock (n := 3) 3 α lam) = 1 := by
    rw [finrank_schurWeylWeightBlock, hkostka, TauCeti.finrank_spechtModule_indiscrete]
  refine ⟨three_ones_casimir_and_eigs.1.1, three_ones_casimir_and_eigs.1.2, hblock, ?_⟩
  rw [three_ones_eig_finrank lam 3 three_ones_casimir_and_eigs.1.2 fun μ h => by
    rcases partition_three_cases μ with rfl | rfl | rfl
    · rfl
    · rw [three_ones_casimir_and_eigs.2.1.2] at h; norm_num at h
    · rw [three_ones_casimir_and_eigs.2.2.2] at h; norm_num at h, hblock]

/-- Casimir eigenvalue, adjacency eigenvalue, and multiplicity `1` for `\lambda = (1, 1, 1)` on
`J(3; (1, 1, 1))` (`§6.4`). -/
theorem spectrum_three_ones_ones :
    let lam : (3 : ℕ).Partition := TauCeti.Nat.Partition.ones 3
    let α : Fin 3 → ℕ := ![1, 1, 1]
    casimirEigenvaluePartition 3 lam = 3 ∧
      johnsonEigenvalue lam α = -3 ∧
      Module.finrank ℂ (schurWeylWeightBlock (n := 3) 3 α lam) = 1 ∧
      Module.finrank ℂ (Module.End.eigenspace (R := ℂ) (adjOp 3 α) (-3)) = 1 := by
  intro lam α
  have hblock : Module.finrank ℂ (schurWeylWeightBlock (n := 3) 3 α lam) = 1 := by
    rw [finrank_schurWeylWeightBlock, three_ones_rowLen_ones, TauCeti.diagramKostkaNumber_rowLen,
      TauCeti.finrank_spechtModule_ones]
  refine ⟨three_ones_casimir_and_eigs.2.2.1, three_ones_casimir_and_eigs.2.2.2, hblock, ?_⟩
  rw [three_ones_eig_finrank lam (-3) three_ones_casimir_and_eigs.2.2.2 fun μ h => by
    rcases partition_three_cases μ with rfl | rfl | rfl
    · rw [three_ones_casimir_and_eigs.1.2] at h; norm_num at h
    · rw [three_ones_casimir_and_eigs.2.1.2] at h; norm_num at h
    · rfl, hblock]

/-- Casimir eigenvalue, adjacency eigenvalue, and multiplicity `4 = 2 \cdot 2` for
`\lambda = (2, 1)` on `J(3; (1, 1, 1))` (`§6.4`). -/
theorem spectrum_three_ones_twoRow :
    let lam : (3 : ℕ).Partition := Nat.Partition.twoRow 3 1 (by decide)
    let α : Fin 3 → ℕ := ![1, 1, 1]
    casimirEigenvaluePartition 3 lam = 9 ∧
      johnsonEigenvalue lam α = 0 ∧
      Module.finrank ℂ (schurWeylWeightBlock (n := 3) 3 α lam) = 4 ∧
      Module.finrank ℂ (Module.End.eigenspace (R := ℂ) (adjOp 3 α) 0) = 4 := by
  intro lam α
  have hsum : ∑ μ : (3 : ℕ).Partition, Module.finrank ℂ (schurWeylWeightBlock (n := 3) 3 α μ) =
      6 := by
    have h6 : Module.finrank ℂ (weightSubspace 3 α) = 6 := by
      rw [finrank_weightSubspace_eq sum_three_ones]; decide
    rw [← h6, ← TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
      (isInternal_schurWeylWeightBlock (n := 3) 3 α).submodule_iSupIndep,
      (isInternal_schurWeylWeightBlock (n := 3) 3 α).submodule_iSup_eq_top, finrank_top]
  have huniv : (Finset.univ : Finset ((3 : ℕ).Partition)) =
      {Nat.Partition.indiscrete 3, lam, TauCeti.Nat.Partition.ones 3} := by
    ext μ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact partition_three_cases μ
  have hne12 : Nat.Partition.indiscrete 3 ≠ lam := fun h => by
    have hc := congrArg (fun p : (3 : ℕ).Partition => p.parts.card) h
    rw [Nat.Partition.indiscrete_parts (by decide), Nat.Partition.twoRow_parts] at hc; simp at hc
  have hne13 : Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.ones 3 := fun h => by
    have hc := congrArg (fun p : (3 : ℕ).Partition => p.parts.card) h
    rw [Nat.Partition.indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts] at hc
    simp at hc
  have hne23 : lam ≠ TauCeti.Nat.Partition.ones 3 := fun h => by
    have hc := congrArg (fun p : (3 : ℕ).Partition => p.parts.card) h
    rw [Nat.Partition.twoRow_parts, TauCeti.Nat.Partition.ones_parts] at hc; simp at hc
  rw [huniv, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
    Finset.sum_singleton, spectrum_three_ones_indiscrete.2.2.1,
    spectrum_three_ones_ones.2.2.1] at hsum
  have hblock : Module.finrank ℂ (schurWeylWeightBlock (n := 3) 3 α lam) = 4 := by omega
  refine ⟨three_ones_casimir_and_eigs.2.1.1, three_ones_casimir_and_eigs.2.1.2, hblock, ?_⟩
  rw [three_ones_eig_finrank lam 0 three_ones_casimir_and_eigs.2.1.2 fun μ h => by
    rcases partition_three_cases μ with rfl | rfl | rfl
    · rw [three_ones_casimir_and_eigs.1.2] at h; norm_num at h
    · rfl
    · rw [three_ones_casimir_and_eigs.2.2.2] at h; norm_num at h, hblock]

/-- Smallest eigenvalue `\theta_{\min} = -3` on `J(3; (1, 1, 1))` (`§6.4`). -/
theorem thetaMin_three_ones
    (hα : ∑ a : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) a = 3 := by decide) :
    thetaMin (![1, 1, 1] : Fin 3 → ℕ) hα = -3 := by
  rw [thetaMin_def]; apply le_antisymm
  · refine Finset.min'_le _ _ (mem_johnsonRealEigenvalues_iff.mpr
      ⟨TauCeti.Nat.Partition.ones 3, ?_, ?_, by rw [three_ones_casimir_and_eigs.2.2.2]; norm_num⟩)
    · rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
        Multiset.card_replicate]
    · rw [three_ones_rowLen_ones, TauCeti.diagramKostkaNumber_rowLen]; exact one_ne_zero
  · refine Finset.le_min' _ _ _ fun r hr => ?_
    obtain ⟨μ, _, _, rfl⟩ := mem_johnsonRealEigenvalues_iff.mp hr
    rcases partition_three_cases μ with rfl | rfl | rfl <;>
      simp [three_ones_casimir_and_eigs.1.2, three_ones_casimir_and_eigs.2.1.2,
        three_ones_casimir_and_eigs.2.2.2]

private noncomputable def multisliceThreeOnesEquivPerm :
    MultisliceVertex 3 3 (![1, 1, 1] : Fin 3 → ℕ) ≃ Equiv.Perm (Fin 3) :=
  { toFun := fun u => Equiv.ofBijective u.1 ((Fintype.bijective_iff_surjective_and_card u.1).mpr
      ⟨fun a => by
        have hc : (Finset.univ.filter fun s : Fin 3 => u.1 s = a).card = 1 := by
          rw [← wordProfile_def, congrFun u.2 a]; fin_cases a <;> rfl
        obtain ⟨s, hs⟩ := Finset.card_pos.mp (hc ▸ Nat.one_pos)
        exact ⟨s, (Finset.mem_filter.mp hs).2⟩, rfl⟩)
    invFun := fun σ => ⟨σ, by
      ext a; rw [wordProfile_def]
      have hf : (Finset.univ.filter fun s : Fin 3 => σ s = a) = {σ.symm a} := by
        ext s; simp [Equiv.eq_symm_apply]
      rw [hf, Finset.card_singleton]; fin_cases a <;> rfl⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Equiv.ext fun _ => rfl }

/-- **Graph isomorphism `J(3; (1, 1, 1)) \cong K_{3,3}` (`§6.4`)**. -/
theorem multicoloredJohnsonGraph_three_ones_iso_completeBipartite :
    Nonempty (multicoloredJohnsonGraph (m := 3) (![1, 1, 1] : Fin 3 → ℕ) ≃g
      completeBipartiteGraph (Fin 3) (Fin 3)) := by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let htoPerm : Equiv.Perm (Fin 3) ≃ Fin 3 ⊕ Fin 3 :=
    { toFun := fun σ => if Equiv.Perm.sign σ = 1 then .inl (σ 0) else .inr (σ 0)
      invFun := fun x => match x with | .inl i => c ^ i.1 | .inr i => c ^ i.1 * τ
      left_inv := by decide, right_inv := by decide }
  let e : MultisliceVertex 3 3 (![1, 1, 1] : Fin 3 → ℕ) ≃ Fin 3 ⊕ Fin 3 :=
    multisliceThreeOnesEquivPerm.trans htoPerm
  have hswap_iff : ∀ u v : MultisliceVertex 3 3 (![1, 1, 1] : Fin 3 → ℕ),
      (multicoloredJohnsonGraph (m := 3) ![1, 1, 1]).Adj u v ↔
        Equiv.Perm.sign (multisliceThreeOnesEquivPerm u) ≠
          Equiv.Perm.sign (multisliceThreeOnesEquivPerm v) := fun u v => by
    rw [multicoloredJohnsonGraph_adj]; constructor
    · rintro ⟨s, t, hst, _, hv⟩
      have hc : multisliceThreeOnesEquivPerm v =
          multisliceThreeOnesEquivPerm u * Equiv.swap s t := Equiv.ext fun i => congrFun hv i
      rw [hc, map_mul, Equiv.Perm.sign_swap hst, mul_neg_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (multisliceThreeOnesEquivPerm u)) with h1 | h1 <;>
        simp [h1]
    · intro hne; let σ := (multisliceThreeOnesEquivPerm u)⁻¹ * multisliceThreeOnesEquivPerm v
      have hsσ : Equiv.Perm.sign σ = -1 := by
        rw [map_mul, map_inv]
        rcases Int.units_eq_one_or (Equiv.Perm.sign (multisliceThreeOnesEquivPerm u)) with h1 | h1
          <;> rcases Int.units_eq_one_or (Equiv.Perm.sign (multisliceThreeOnesEquivPerm v)) with
            h2 | h2 <;> simp_all
      have hσ_swap : ∀ π : Equiv.Perm (Fin 3), Equiv.Perm.sign π = -1 →
          ∃ s t : Fin 3, s ≠ t ∧ π = Equiv.swap s t := by decide
      obtain ⟨s, t, hst, hσ_eq⟩ := hσ_swap σ hsσ
      have hv_eq : v.1 = u.1 ∘ ⇑(Equiv.swap s t) := by
        ext i; have hi := congrArg (fun π : Equiv.Perm (Fin 3) =>
          (multisliceThreeOnesEquivPerm u * π) i) hσ_eq
        simpa [σ, multisliceThreeOnesEquivPerm] using congrArg Fin.val hi
      exact ⟨s, t, hst, fun h => hst ((multisliceThreeOnesEquivPerm u).injective h), hv_eq⟩
  refine ⟨⟨e, fun {u v} => ?_⟩⟩; rw [hswap_iff]
  have he_sign : ∀ w : MultisliceVertex 3 3 (![1, 1, 1] : Fin 3 → ℕ),
      (e w).isLeft = true ↔ Equiv.Perm.sign (multisliceThreeOnesEquivPerm w) = 1 := fun w => by
    dsimp [e, htoPerm]; split_ifs with hs <;> simp [hs]
  have hcb : ∀ x y : Fin 3 ⊕ Fin 3,
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y ↔ x.isLeft ≠ y.isLeft := by
    rintro (a | a) (b | b) <;> simp [completeBipartiteGraph]
  rw [hcb, show ((e u).isLeft ≠ (e v).isLeft) ↔
      ¬((e u).isLeft = true ↔ (e v).isLeft = true) by
    cases (e u).isLeft <;> cases (e v).isLeft <;> decide, he_sign u, he_sign v]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (multisliceThreeOnesEquivPerm u)) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign (multisliceThreeOnesEquivPerm v)) with h2 | h2 <;>
    simp [h1, h2]

/-- **Sharpness of the Hoffman bound on `J(3; (1, 1, 1))` (`§6.4`)**: every independent set has
at most `3` vertices, and the set of even permutations attains size `3`. -/
theorem hoffman_bound_three_ones_sharp :
    (∀ S : Finset (MultisliceVertex 3 3 (![1, 1, 1] : Fin 3 → ℕ)),
      (multicoloredJohnsonGraph (m := 3) ![1, 1, 1]).IsIndepSet (S : Set _) → S.card ≤ 3) ∧
      ∃ S : Finset (MultisliceVertex 3 3 (![1, 1, 1] : Fin 3 → ℕ)),
        (multicoloredJohnsonGraph (m := 3) ![1, 1, 1]).IsIndepSet (S : Set _) ∧ S.card = 3 := by
  refine ⟨fun S hS => ?_, ?_⟩
  · have hb := hoffman_bound_multicoloredJohnsonGraph (![1, 1, 1] : Fin 3 → ℕ)
      sum_three_ones two_pos_three_ones hS
    rw [v_example_three_ones, d_example_three_ones, thetaMin_three_ones] at hb
    norm_num at hb; exact_mod_cast hb
  · let S : Finset (MultisliceVertex 3 3 (![1, 1, 1] : Fin 3 → ℕ)) :=
      Finset.univ.filter fun u => Equiv.Perm.sign (multisliceThreeOnesEquivPerm u) = 1
    refine ⟨S, fun u hu v hv _ hadj => ?_, ?_⟩
    · obtain ⟨s, t, hst, _, hv_eq⟩ := (multicoloredJohnsonGraph_adj ![1, 1, 1] u v).mp hadj
      have hc : multisliceThreeOnesEquivPerm v =
          multisliceThreeOnesEquivPerm u * Equiv.swap s t := Equiv.ext fun i => congrFun hv_eq i
      have hsu : Equiv.Perm.sign (multisliceThreeOnesEquivPerm u) = 1 :=
        (Finset.mem_filter.mp hu).2
      have hsv : Equiv.Perm.sign (multisliceThreeOnesEquivPerm v) = 1 :=
        (Finset.mem_filter.mp hv).2
      rw [hc, map_mul, hsu, Equiv.Perm.sign_swap hst] at hsv; cases hsv
    · have hcard : S.card = (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) =>
          Equiv.Perm.sign σ = 1).card :=
        Finset.card_bij (fun u _ => multisliceThreeOnesEquivPerm u)
          (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h => multisliceThreeOnesEquivPerm.injective h)
          (fun σ hσ => ⟨multisliceThreeOnesEquivPerm.symm σ,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hσ).2⟩,
            multisliceThreeOnesEquivPerm.apply_symm_apply σ⟩)
      rw [hcard]; decide

end ExampleThreeOnes

end Papers.arxiv_2607_13208
