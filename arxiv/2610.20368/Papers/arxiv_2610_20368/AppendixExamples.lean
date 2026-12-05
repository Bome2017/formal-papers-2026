module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Degeneracy graph determinants and higher-dimensional Young diagrams", arXiv:2610.20368 (v1),
   https://arxiv.org/abs/2610.20368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20368.CASSAlgebra
public import Papers.arxiv_2610_20368.RecursiveInverse
public import Papers.arxiv_2610_20368.WorkedExamples

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Appendix Worked Examples and CASS Projector Expansions

Formalizes the remaining worked examples of `arXiv:2610.20368v1` (`Proof-Geom-ExtendedV6.tex`)
under standard Lean axioms:
1. Section 4.3 (`sec:inverse-evaluation`, L2395–2433): explicit change-of-basis matrix $U$,
   recursive inverse $\mathcal{N}^{-1}$ (`recursiveNewtonInv`), and CASS algebra projector
   expansions for $P_{T_1}, P_{T_2}, P_{T_3}$ on `graphD23` ($D = (2, 3)$, $p_1 = [1, 2]$).
2. Section 3.5 (`fig:k2`) and Appendix A.1 (`app:D247`): the running example `graphD247`
   ($D = (2, 4, 7)$, $p_1 = [2, 2]$, $c_2 = [2, 1, 2, 2]$), its $V_1$ 2D Young diagrams $(2, 1)$
   and $(2, 2)$, sibling exponents, and $\det \mathcal{M} = \det \mathcal{N}$.
3. Appendix A.2 (`app:D410`) and Section 3.5 (`sec:youngexamples`): the example `graphD410`
   ($D = (4, 10)$, $p_1 = [2, 2, 3, 3]$), survival sets $R_1(d)$, sibling exponents, and
   $\det \mathcal{M} = \det \mathcal{N}$ (`eq:detD410`).

## Source correspondence
`arXiv:2610.20368v1` (`Proof-Geom-ExtendedV6.tex`), Section 4.3 (L2395–2433), Section 3.5
(`sec:youngexamples`, `fig:k2`, L1901–1966), Appendix A.1 (`app:D247`, L2505–2700), and Appendix A.2
(`app:D410`, `eq:R1D410`, `eq:detD410`, L2702–3111). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_20368

private theorem fin_eq2 {n : ℕ} [NeZero n] (x : Fin n) (hn : n = 2) : x = 0 ∨ x = 1 := by
  subst hn; rcases x with ⟨_ | _ | _, _⟩ <;>
    [exact .inl (Fin.ext rfl); exact .inr (Fin.ext rfl); omega]

private theorem fin_eq3 {n : ℕ} [NeZero n] (x : Fin n) (hn : n = 3) :
    x = 0 ∨ x = 1 ∨ x = 2 := by
  subst hn; rcases x with ⟨_ | _ | _ | _, _⟩ <;>
    [exact .inl (Fin.ext rfl); exact .inr (.inl (Fin.ext rfl));
     exact .inr (.inr (Fin.ext rfl)); omega]

private theorem fin_eq4 {n : ℕ} [NeZero n] (x : Fin n) (hn : n = 4) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  subst hn; rcases x with ⟨_ | _ | _ | _ | _, _⟩ <;>
    [exact .inl (Fin.ext rfl); exact .inr (.inl (Fin.ext rfl));
     exact .inr (.inr (.inl (Fin.ext rfl))); exact .inr (.inr (.inr (Fin.ext rfl))); omega]

private theorem card_filter_singleton {α : Type*} (a : α) (P : α → Prop) [DecidablePred P] :
    (({a} : Finset α).filter P).card = if P a then 1 else 0 := by
  by_cases ha : P a <;> simp [Finset.filter_singleton, ha]

private theorem card_filter_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (P : α → Prop) [DecidablePred P] :
    (({a, b} : Finset α).filter P).card = (if P a then 1 else 0) + (if P b then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_singleton]
  by_cases ha : P a <;> by_cases hb : P b <;> simp [ha, hb, Finset.card_insert_of_notMem, hab]

private theorem sum_Icc_pnat_nat {a : ℕ+} {n : ℕ} (ha : (a : ℕ) = n) (f : ℕ+ → ℕ)
    (g : ℕ → ℕ) (hfg : ∀ r, f r = g (r : ℕ)) :
    ∑ r ∈ Finset.Icc 1 a, f r = ∑ k ∈ Finset.range n, g (k + 1) := by
  subst ha
  refine (Finset.sum_congr rfl fun r _ ↦ hfg r).trans (Finset.sum_bij (fun x _ ↦ x.natPred)
    (fun x hx ↦ Finset.mem_range.mpr (by
      have := x.pos; have := (PNat.coe_le_coe x a).mpr (Finset.mem_Icc.mp hx).2
      change (x : ℕ) - 1 < (a : ℕ); omega))
    (fun a₁ _ b₁ _ h ↦ PNat.eq (by
      have := a₁.pos; have := b₁.pos; change (a₁ : ℕ) - 1 = (b₁ : ℕ) - 1 at h; omega))
    (fun k hk ↦ ⟨k.succPNat, Finset.mem_Icc.mpr ⟨one_le, (PNat.coe_le_coe _ _).mp (by
      rw [Nat.succPNat_coe]; exact Finset.mem_range.mp hk)⟩, by simp⟩) (fun _ _ ↦ by simp))

private theorem castNode_val {L : ℕ} {Γ : DegeneracyGraph L} {i₁ i₂ : Fin (L + 1)} (h : i₁ = i₂)
    (p : Γ.Node i₁) : (Γ.castNode h p).1 = p.1 := by cases h; rfl

private theorem card_children_cast_eq {L : ℕ} (Γ : DegeneracyGraph L) {i j : Fin L} (hij : i = j)
    {k : Fin (L + 1)} (hk1 : k = i.castSucc) (hk2 : k = j.castSucc) (u : Γ.Node k) :
    (Γ.children i (Γ.castNode hk1 u)).card = (Γ.children j (Γ.castNode hk2 u)).card := by
  subst hij; rfl

private theorem sum_fin_eq_three {n : ℕ} (hn : n = 3) {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) :
    ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_three]; rfl

private theorem prod_fin_eq_two {n : ℕ} (hn : n = 2) {M : Type*} [CommMonoid M]
    (f : Fin n → M) :
    ∏ i, f i = f ⟨0, by omega⟩ * f ⟨1, by omega⟩ := by
  subst hn; rw [Fin.prod_univ_two]; rfl

private theorem prod_fin_eq_four {n : ℕ} (hn : n = 4) {M : Type*} [CommMonoid M]
    (f : Fin n → M) :
    ∏ i, f i = f ⟨0, by omega⟩ * f ⟨1, by omega⟩ * f ⟨2, by omega⟩ * f ⟨3, by omega⟩ := by
  subst hn; rw [Fin.prod_univ_four]; rfl

private theorem siblingExp_congr {L : ℕ} {Γ : DegeneracyGraph L} {i : Fin L}
    {p p' q q' : Γ.Node i.succ} (hp : p = p') (hq : q = q')
    (hpq : Γ.Siblings i p q) (hlt : p < q) (hpq' : Γ.Siblings i p' q') (hlt' : p' < q') :
    Γ.siblingExp i p q hpq hlt = Γ.siblingExp i p' q' hpq' hlt' := by
  subst hp; subst hq; rfl

private theorem vec3_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private theorem vec3_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private theorem vec3_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private theorem parent_ofChildCounts_eq {L : ℕ} {D : Fin (L + 1) → ℕ} {hD0 : D 0 = 1}
    {c : Fin L → List ℕ} {hlen hsum hpos} {i : Fin L}
    {v : (DegeneracyGraph.ofChildCounts D hD0 c hlen hsum hpos).Node i.succ}
    {u : (DegeneracyGraph.ofChildCounts D hD0 c hlen hsum hpos).Node i.castSucc}
    (h : ((c i).take u.1).sum ≤ v.1 ∧ v.1 < ((c i).take (u.1 + 1)).sum) :
    (DegeneracyGraph.ofChildCounts D hD0 c hlen hsum hpos).parent i v = u :=
  (DegeneracyGraph.parent_ofChildCounts_iff D hD0 c hlen hsum hpos i v u).mpr h

private theorem children_eq_of_parent_eq {L : ℕ} (Γ : DegeneracyGraph L) (i : Fin L)
    (f : Γ.Node i.succ → Γ.Node i.castSucc) (hf : ∀ v, Γ.parent i v = f v)
    (u : Γ.Node i.castSucc) (S : Finset (Γ.Node i.succ))
    (hS : Finset.univ.filter (fun v ↦ f v = u) = S) : Γ.children i u = S :=
  (DegeneracyGraph.children_def Γ i u).trans
    ((Finset.filter_congr fun v _ ↦ by rw [hf v]).trans hS)

private theorem prod_attach_pair_congr {α β : Type*} [LinearOrder α] [CommMonoid β]
    {s : Finset α} (e : α → α → β)
    (f : (p : {x // x ∈ s}) → (q : {x // x ∈ s.filter (p.1 < ·)}) → β)
    (he : ∀ p q, f p q = e p.1 q.1) :
    (∏ p ∈ s.attach, ∏ q ∈ (s.filter (p.1 < ·)).attach, f p q) =
      ∏ p ∈ s, ∏ q ∈ s.filter (p < ·), e p q := by
  have h1 : ∀ p ∈ s.attach, (∏ q ∈ (s.filter (p.1 < ·)).attach, f p q) =
      ∏ q ∈ s.filter (p.1 < ·), e p.1 q := fun p _ ↦ by
    rw [← Finset.prod_attach (s.filter (p.1 < ·)) (e p.1)]
    exact Finset.prod_congr rfl fun q _ ↦ he p q
  rw [Finset.prod_congr rfl h1, Finset.prod_attach s fun p ↦ ∏ q ∈ s.filter (p < ·), e p q]

private theorem prod_ordered_singleton {α β : Type*} [LinearOrder α] [CommMonoid β] (a : α)
    (e : α → α → β) :
    (∏ p ∈ ({a} : Finset α), ∏ q ∈ ({a} : Finset α).filter (p < ·), e p q) = 1 := by
  rw [Finset.prod_singleton]
  exact Finset.prod_eq_one fun q hq ↦ absurd (Finset.mem_filter.mp hq).2
    (by rw [Finset.mem_singleton.mp (Finset.mem_filter.mp hq).1]; exact lt_irrefl a)

private theorem prod_ordered_pair {α β : Type*} [LinearOrder α] [CommMonoid β] {a b : α}
    (hab : a < b) (e : α → α → β) :
    (∏ p ∈ ({a, b} : Finset α), ∏ q ∈ ({a, b} : Finset α).filter (p < ·), e p q) = e a b := by
  rw [Finset.prod_pair hab.ne]
  have hfa : ({a, b} : Finset α).filter (a < ·) = {b} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hq, haq⟩ ↦ hq.elim (fun h ↦ absurd h haq.ne') id, fun h ↦ ⟨.inr h, h ▸ hab⟩⟩
  have hfb : ({a, b} : Finset α).filter (b < ·) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hqb
      · exact not_lt_of_gt hab
      · rw [Finset.mem_singleton.mp hqb]; exact lt_irrefl b
  rw [hfa, hfb, Finset.prod_singleton, Finset.prod_empty, mul_one]

private theorem prod_ordered_triple {α β : Type*} [LinearOrder α] [CommMonoid β] {a b c : α}
    (hab : a < b) (hbc : b < c) (e : α → α → β) :
    (∏ p ∈ ({a, b, c} : Finset α), ∏ q ∈ ({a, b, c} : Finset α).filter (p < ·), e p q) =
      e a b * e a c * e b c := by
  have hac : a < c := hab.trans hbc
  rw [Finset.prod_insert (by simp [hab.ne, hac.ne]), Finset.prod_pair hbc.ne]
  have hfa : ({a, b, c} : Finset α).filter (a < ·) = {b, c} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hq, haq⟩ ↦ hq.elim (fun h ↦ absurd h haq.ne') id,
      fun hq ↦ ⟨.inr hq, hq.elim (· ▸ hab) (· ▸ hac)⟩⟩
  have hfb : ({a, b, c} : Finset α).filter (b < ·) = {c} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hq, hbq⟩ ↦ hq.elim (fun h ↦ absurd (h ▸ hbq) (not_lt_of_gt hab))
      (·.elim (fun h ↦ absurd h hbq.ne') id), fun h ↦ ⟨.inr (.inr h), h ▸ hbc⟩⟩
  have hfc : ({a, b, c} : Finset α).filter (c < ·) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact not_lt_of_gt hac
      · rcases Finset.mem_insert.mp hq with rfl | hqc
        · exact not_lt_of_gt hbc
        · rw [Finset.mem_singleton.mp hqc]; exact lt_irrefl c
  rw [hfa, hfb, hfc, Finset.prod_pair hbc.ne, Finset.prod_singleton, Finset.prod_empty, mul_one,
    mul_assoc]

/-! ### 1. §4.3 Worked Projector Example for `graphD23` (`D = (2, 3)`, `p₁ = [1, 2]`) -/

section ProjectorExampleD23

private theorem graphD23_parent_one (v : graphD23.Node 2) :
    graphD23.parent 1 v = if v.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩ := by
  rcases fin_eq3 v rfl with rfl | rfl | rfl <;> exact parent_ofChildCounts_eq (by decide)

private theorem graphD23_children_one (u : graphD23.Node 1) :
    graphD23.children 1 u = if u.1 = 0 then {⟨0, by decide⟩}
      else {⟨1, by decide⟩, ⟨2, by decide⟩} := by
  rcases fin_eq2 u rfl with rfl | rfl <;>
    exact children_eq_of_parent_eq graphD23 1 _ graphD23_parent_one _ _ (by decide)

private theorem graphD23_anc0 (v : graphD23.FinalNode) :
    graphD23.ancestor v (0 : Fin 2).succ = ![0, 1, 1] v := by
  have h2 : graphD23.ancestor v 1 = graphD23.parent 1 v := by
    change graphD23.ancestor v (1 : Fin 2).castSucc = _
    rw [graphD23.ancestor_castSucc]
    exact congrArg (graphD23.parent 1) (graphD23.ancestor_last v)
  refine h2.trans ?_
  rw [graphD23_parent_one]
  rcases fin_eq3 v rfl with rfl | rfl | rfl <;> decide

/-- Distinct sibling eigenvalues on `graphD23` follow from $x^{(1)}_0 \ne x^{(1)}_1$ and
$x^{(2)}_1 \ne x^{(2)}_2$. -/
theorem graphD23_injOn_children {F : Type*} (x : graphD23.Eigenvalues F)
    (hx0 : x 0 0 ≠ x 0 1) (hx1 : x 1 1 ≠ x 1 2) (i : Fin 2)
    (u : graphD23.Node i.castSucc) : Set.InjOn (x i) (graphD23.children i u) := by
  rcases fin_eq2 i rfl with rfl | rfl
  · intro a _ b _ h
    rcases fin_eq2 a rfl with rfl | rfl <;> rcases fin_eq2 b rfl with rfl | rfl <;>
      first | rfl | exact absurd h hx0 | exact absurd h.symm hx0
  · intro a ha b hb h
    rw [graphD23_children_one] at ha hb
    rcases fin_eq2 u rfl with rfl | rfl
    · have hu0 : (0 : graphD23.Node 1).1 = 0 := rfl
      rw [hu0, ite_eq_left rfl] at ha hb
      exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
    · have hu1 : (1 : graphD23.Node 1).1 = 1 := rfl
      rw [hu1, ite_eq_right Nat.one_ne_zero] at ha hb
      rcases Finset.mem_insert.mp ha with rfl | ha'' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb''
      · rfl
      · rw [Finset.mem_singleton.mp hb''] at h; exact absurd h hx1
      · rw [Finset.mem_singleton.mp ha''] at h; exact absurd h.symm hx1
      · rw [Finset.mem_singleton.mp ha'', Finset.mem_singleton.mp hb'']

/-- Explicit unitriangular change-of-basis matrix $U$ for `graphD23` (§4.3, L2400–2401). -/
theorem graphD23_newtonChangeMatrix_eq {R : Type*} [CommRing R] (x : graphD23.Eigenvalues R) :
    graphD23.newtonChangeMatrix x (by decide) = !![1, -x 0 0, -x 1 1; 0, 1, 0; 0, 0, 1] := by
  have he0 : ((⟨0, fun _ ↦ 1⟩ : RankData 2).expVec) = ![0, 0] := by
    ext k; rcases fin_eq2 k rfl with rfl | rfl
    · exact (RankData.expVec_zero (by decide) _).trans rfl
    · exact (RankData.expVec_succ _ 0).trans (by decide)
  have he1 : ((⟨1, fun _ ↦ 1⟩ : RankData 2).expVec) = ![1, 0] := by
    ext k; rcases fin_eq2 k rfl with rfl | rfl
    · exact (RankData.expVec_zero (by decide) _).trans rfl
    · exact (RankData.expVec_succ _ 0).trans (by decide)
  have he2 : ((⟨0, fun _ ↦ 2⟩ : RankData 2).expVec) = ![0, 1] := by
    ext k; rcases fin_eq2 k rfl with rfl | rfl
    · exact (RankData.expVec_zero (by decide) _).trans rfl
    · exact (RankData.expVec_succ _ 0).trans (by decide)
  have hs0 : (Finsupp.equivFunOnFinite.symm (![0, 0] : Fin 2 → ℕ) : Fin 2 →₀ ℕ) = 0 := by
    ext k; rcases fin_eq2 k rfl with rfl | rfl <;> simp
  have hs1 : (Finsupp.equivFunOnFinite.symm (![1, 0] : Fin 2 → ℕ) : Fin 2 →₀ ℕ) =
      Finsupp.single 0 1 := by
    ext k; rcases fin_eq2 k rfl with rfl | rfl <;> simp
  have hs2 : (Finsupp.equivFunOnFinite.symm (![0, 1] : Fin 2 → ℕ) : Fin 2 →₀ ℕ) =
      Finsupp.single 1 1 := by
    ext k; rcases fin_eq2 k rfl with rfl | rfl <;> simp
  have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
    have := Finsupp.ext_iff.mp h 0; simp at this
  have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := Finsupp.ext_iff.mp h 1; simp at this
  have h12 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := Finsupp.ext_iff.mp h 0; simp at this
  ext S T
  rw [DegeneracyGraph.newtonChangeMatrix_apply, graphD23_graphNewtonPoly, graphD23_rankDataOfNode]
  rcases fin_eq3 S rfl with rfl | rfl | rfl <;>
    rcases fin_eq3 T rfl with rfl | rfl | rfl <;>
    (simp [he0, he1, he2, hs0, hs1, hs2, MvPolynomial.coeff_one,
      MvPolynomial.coeff_X, MvPolynomial.coeff_C, h01, h02, h12, h01.symm, h02.symm, h12.symm];
     rfl)

/-- Explicit inverse $\mathcal{N}^{-1}$ of the Newton evaluation matrix of `graphD23`
(§4.3, L2404–2431). -/
theorem graphD23_inv_newtonEvalMatrix_eq {F : Type*} [Field F] (x : graphD23.Eigenvalues F)
    (hx0 : x 0 0 ≠ x 0 1) (hx1 : x 1 1 ≠ x 1 2) :
    (graphD23.newtonEvalMatrix x (by decide))⁻¹ =
      !![1, (x 1 0 - x 1 1) / (x 1 2 - x 1 1), -(x 1 0 - x 1 1) / (x 1 2 - x 1 1);
         -(x 0 1 - x 0 0)⁻¹,
           (x 1 2 - x 1 0) / ((x 0 1 - x 0 0) * (x 1 2 - x 1 1)),
           (x 1 0 - x 1 1) / ((x 0 1 - x 0 0) * (x 1 2 - x 1 1));
         0, -(x 1 2 - x 1 1)⁻¹, (x 1 2 - x 1 1)⁻¹] := by
  have h0 : x 0 1 - x 0 0 ≠ 0 := sub_ne_zero.mpr hx0.symm
  have h1 : x 1 2 - x 1 1 ≠ 0 := sub_ne_zero.mpr hx1.symm
  refine Matrix.inv_eq_right_inv ?_
  rw [graphD23_newtonEvalMatrix_eq]
  have hmul : (!![1, 0, x 1 0 - x 1 1; 1, x 0 1 - x 0 0, 0;
        1, x 0 1 - x 0 0, x 1 2 - x 1 1] *
      !![1, (x 1 0 - x 1 1) / (x 1 2 - x 1 1), -(x 1 0 - x 1 1) / (x 1 2 - x 1 1);
         -(x 0 1 - x 0 0)⁻¹,
           (x 1 2 - x 1 0) / ((x 0 1 - x 0 0) * (x 1 2 - x 1 1)),
           (x 1 0 - x 1 1) / ((x 0 1 - x 0 0) * (x 1 2 - x 1 1));
         0, -(x 1 2 - x 1 1)⁻¹, (x 1 2 - x 1 1)⁻¹] : Matrix (Fin 3) (Fin 3) F) = 1 := by
    ext i j
    rcases fin_eq3 i rfl with rfl | rfl | rfl <;> rcases fin_eq3 j rfl with rfl | rfl | rfl <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply];
       simp only [Matrix.of_apply, vec3_0, vec3_1, vec3_2];
       split_ifs with h
       · first | exact absurd h (by decide) | (field_simp; ring)
       · field_simp; ring)
  exact hmul

private theorem graphD23_inv_col2 {F : Type*} [Field F] (x : graphD23.Eigenvalues F)
    (hx0 : x 0 0 ≠ x 0 1) (hx1 : x 1 1 ≠ x 1 2)
    (h0lt : 0 < graphD23.layerCard (Fin.last 2))
    (h1lt : 1 < graphD23.layerCard (Fin.last 2))
    (h2lt : 2 < graphD23.layerCard (Fin.last 2)) :
    let Ninv := (graphD23.newtonEvalMatrix x (by decide))⁻¹
    Ninv ⟨0, h0lt⟩ ⟨2, h2lt⟩ = -(x 1 0 - x 1 1) / (x 1 2 - x 1 1) ∧
    Ninv ⟨1, h1lt⟩ ⟨2, h2lt⟩ = (x 1 0 - x 1 1) / ((x 0 1 - x 0 0) * (x 1 2 - x 1 1)) ∧
    Ninv ⟨2, h2lt⟩ ⟨2, h2lt⟩ = (x 1 2 - x 1 1)⁻¹ := by
  intro Ninv; dsimp only [Ninv]
  rw [graphD23_inv_newtonEvalMatrix_eq x hx0 hx1]
  exact ⟨rfl, rfl, rfl⟩

private theorem graphD23_inv_col0 {F : Type*} [Field F] (x : graphD23.Eigenvalues F)
    (hx0 : x 0 0 ≠ x 0 1) (hx1 : x 1 1 ≠ x 1 2)
    (h0lt : 0 < graphD23.layerCard (Fin.last 2))
    (h1lt : 1 < graphD23.layerCard (Fin.last 2))
    (h2lt : 2 < graphD23.layerCard (Fin.last 2)) :
    let Ninv := (graphD23.newtonEvalMatrix x (by decide))⁻¹
    Ninv ⟨0, h0lt⟩ ⟨0, h0lt⟩ = 1 ∧
    Ninv ⟨1, h1lt⟩ ⟨0, h0lt⟩ = -(x 0 1 - x 0 0)⁻¹ ∧
    Ninv ⟨2, h2lt⟩ ⟨0, h0lt⟩ = 0 := by
  intro Ninv; dsimp only [Ninv]
  rw [graphD23_inv_newtonEvalMatrix_eq x hx0 hx1]
  exact ⟨rfl, rfl, rfl⟩

/-- Explicit matrix of `graphD23.recursiveNewtonInv` coinciding with $\mathcal{N}^{-1}$. -/
theorem graphD23_recursiveNewtonInv_eq {F : Type*} [Field F] (x : graphD23.Eigenvalues F)
    (hx0 : x 0 0 ≠ x 0 1) (hx1 : x 1 1 ≠ x 1 2) :
    graphD23.recursiveNewtonInv (by decide) x (graphD23_injOn_children x hx0 hx1) =
      !![1, (x 1 0 - x 1 1) / (x 1 2 - x 1 1), -(x 1 0 - x 1 1) / (x 1 2 - x 1 1);
         -(x 0 1 - x 0 0)⁻¹,
           (x 1 2 - x 1 0) / ((x 0 1 - x 0 0) * (x 1 2 - x 1 1)),
           (x 1 0 - x 1 1) / ((x 0 1 - x 0 0) * (x 1 2 - x 1 1));
         0, -(x 1 2 - x 1 1)⁻¹, (x 1 2 - x 1 1)⁻¹] :=
  (graphD23.recursiveNewtonInv_eq_inv (by decide) x (graphD23_injOn_children x hx0 hx1)).trans
    (graphD23_inv_newtonEvalMatrix_eq x hx0 hx1)

/-- Explicit entries of column $T_3$ of `recursiveNewtonInv` (`c_{T_1}`, `c_{T_2}`, `c_{T_3}`
at §4.3 L2413–2421). -/
theorem graphD23_recursiveNewtonInv_col_T3 {F : Type*} [Field F] (x : graphD23.Eigenvalues F)
    (hx0 : x 0 0 ≠ x 0 1) (hx1 : x 1 1 ≠ x 1 2) :
    let Ninv := graphD23.recursiveNewtonInv (by decide) x (graphD23_injOn_children x hx0 hx1)
    Ninv 0 2 = -(x 1 0 - x 1 1) / (x 1 2 - x 1 1) ∧
    Ninv 1 2 = (x 1 0 - x 1 1) / ((x 0 1 - x 0 0) * (x 1 2 - x 1 1)) ∧
    Ninv 2 2 = (x 1 2 - x 1 1)⁻¹ := by
  intro Ninv
  dsimp only [Ninv]
  rw [graphD23_recursiveNewtonInv_eq x hx0 hx1]
  exact ⟨rfl, rfl, rfl⟩

/-- Explicit entries of column $T_1$ of `recursiveNewtonInv` (`c_{T_1}`, `c_{T_2}`, `c_{T_3}`
at §4.3 L2428–2429). -/
theorem graphD23_recursiveNewtonInv_col_T1 {F : Type*} [Field F] (x : graphD23.Eigenvalues F)
    (hx0 : x 0 0 ≠ x 0 1) (hx1 : x 1 1 ≠ x 1 2) :
    let Ninv := graphD23.recursiveNewtonInv (by decide) x (graphD23_injOn_children x hx0 hx1)
    Ninv 0 0 = 1 ∧ Ninv 1 0 = -(x 0 1 - x 0 0)⁻¹ ∧ Ninv 2 0 = 0 := by
  intro Ninv
  dsimp only [Ninv]
  rw [graphD23_recursiveNewtonInv_eq x hx0 hx1]
  exact ⟨rfl, rfl, rfl⟩

private theorem graphD23_cassGen_zero {F : Type*} [Field F] (x : graphD23.Eigenvalues F)
    (j : graphD23.FinalNode) :
    graphD23.cassGen (Pi.basisFun F graphD23.FinalNode) x 0 j = ![x 0 0, x 0 1, x 0 1] j := by
  rw [graphD23.cassGen_eq_sum_final]
  simp only [Pi.basisFun_apply, graphD23_anc0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single j fun T hT ↦ by
    simp [Pi.single_eq_of_ne hT.symm]]
  rw [Pi.single_eq_same, mul_one]
  rcases fin_eq3 j rfl with rfl | rfl | rfl <;> rfl

/-- Explicit projector expansion of $P_{T_3}$ in the CASS algebra `graphD23.FinalNode → F`
(§4.3, L2425). -/
theorem graphD23_projector_T3 {F : Type*} [Field F] (x : graphD23.Eigenvalues F)
    (hx0 : x 0 0 ≠ x 0 1) (hx1 : x 1 1 ≠ x 1 2) :
    let P := Pi.basisFun F graphD23.FinalNode
    let C₀ := graphD23.cassGen P x 0
    let C₁ := graphD23.cassGen P x 1
    P ⟨2, by decide⟩ =
      (x 1 2 - x 1 1)⁻¹ •
        ((C₁ - x 1 1 • 1) - (x 1 0 - x 1 1) • 1 +
          ((x 1 0 - x 1 1) / (x 0 1 - x 0 0)) • (C₀ - x 0 0 • 1)) := by
  intro P C₀ C₁
  have hunit : ∀ (i : Fin 2) (u : graphD23.Node i.castSucc) ⦃p q : graphD23.Node i.succ⦄,
      p ∈ graphD23.children i u → q ∈ graphD23.children i u → p < q → IsUnit (x i q - x i p) :=
    fun i u _ _ hp hq hpq ↦
      graphD23.isUnit_sub_of_injOn_children x (graphD23_injOn_children x hx0 hx1) i u hp hq hpq
  have hP := graphD23.projector_eq_sum_inv_newton P
    (graphD23.completeOrthogonalIdempotents_piBasisFun F) x (by decide) hunit ⟨2, by decide⟩
  have hc2 := graphD23_inv_col2 x hx0 hx1 (by decide) (by decide) (by decide)
  rw [sum_fin_eq_three (rfl : graphD23.layerCard (Fin.last 2) = 3)] at hP
  rw [hc2.1, hc2.2.1, hc2.2.2] at hP
  have hN0 : MvPolynomial.aeval (graphD23.cassGen P x)
      (graphD23.graphNewtonPoly x (by decide) 0) = 1 := by
    rw [graphD23_graphNewtonPoly]; simp
  have hN1 : MvPolynomial.aeval (graphD23.cassGen P x)
      (graphD23.graphNewtonPoly x (by decide) 1) = C₀ - x 0 0 • 1 := by
    rw [graphD23_graphNewtonPoly]; simp [C₀, Algebra.algebraMap_eq_smul_one]
  have hN2 : MvPolynomial.aeval (graphD23.cassGen P x)
      (graphD23.graphNewtonPoly x (by decide) 2) = C₁ - x 1 1 • 1 := by
    rw [graphD23_graphNewtonPoly]; simp [C₁, Algebra.algebraMap_eq_smul_one]
  change MvPolynomial.aeval (graphD23.cassGen P x)
    (graphD23.graphNewtonPoly x (by decide) ⟨0, by decide⟩) = 1 at hN0
  change MvPolynomial.aeval (graphD23.cassGen P x)
    (graphD23.graphNewtonPoly x (by decide) ⟨1, by decide⟩) = C₀ - x 0 0 • 1 at hN1
  change MvPolynomial.aeval (graphD23.cassGen P x)
    (graphD23.graphNewtonPoly x (by decide) ⟨2, by decide⟩) = C₁ - x 1 1 • 1 at hN2
  rw [hN0, hN1, hN2] at hP
  change P ⟨2, by decide⟩ = _
  rw [hP]
  have h0 : x 0 1 - x 0 0 ≠ 0 := sub_ne_zero.mpr hx0.symm
  have h1 : x 1 2 - x 1 1 ≠ 0 := sub_ne_zero.mpr hx1.symm
  ext k
  rcases fin_eq3 k rfl with rfl | rfl | rfl <;>
    (simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul];
      field_simp; ring)

/-- Alternate simplified form of $P_{T_3}$ in the CASS algebra (§4.3, L2426). -/
theorem graphD23_projector_T3_alt {F : Type*} [Field F] (x : graphD23.Eigenvalues F)
    (hx0 : x 0 0 ≠ x 0 1) (hx1 : x 1 1 ≠ x 1 2) :
    let P := Pi.basisFun F graphD23.FinalNode
    let C₀ := graphD23.cassGen P x 0
    let C₁ := graphD23.cassGen P x 1
    P ⟨2, by decide⟩ =
      (x 1 2 - x 1 1)⁻¹ •
        ((C₁ - x 1 1 • 1) - ((x 1 0 - x 1 1) / (x 0 0 - x 0 1)) • (C₀ - x 0 1 • 1)) := by
  intro P C₀ C₁
  rw [graphD23_projector_T3 x hx0 hx1]
  have h0 : x 0 0 - x 0 1 ≠ 0 := sub_ne_zero.mpr hx0
  have h0' : x 0 1 - x 0 0 ≠ 0 := sub_ne_zero.mpr hx0.symm
  have h1 : x 1 2 - x 1 1 ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hc₀ : ∀ j : graphD23.FinalNode,
      graphD23.cassGen (Pi.basisFun F graphD23.FinalNode) x 0 j = ![x 0 0, x 0 1, x 0 1] j :=
    graphD23_cassGen_zero x
  dsimp only [P, C₀, C₁]
  ext k
  rcases fin_eq3 k rfl with rfl | rfl | rfl <;>
    (simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, hc₀];
      dsimp; field_simp; ring)

/-- Explicit projector expansion of $P_{T_1} = (C_1 - x_2)/(x_1 - x_2)$ in the CASS algebra
`graphD23.FinalNode → F` (§4.3, L2430). -/
theorem graphD23_projector_T1 {F : Type*} [Field F] (x : graphD23.Eigenvalues F)
    (hx0 : x 0 0 ≠ x 0 1) (hx1 : x 1 1 ≠ x 1 2) :
    let P := Pi.basisFun F graphD23.FinalNode
    let C₀ := graphD23.cassGen P x 0
    P ⟨0, by decide⟩ = (x 0 0 - x 0 1)⁻¹ • (C₀ - x 0 1 • 1) := by
  intro P C₀
  have hunit : ∀ (i : Fin 2) (u : graphD23.Node i.castSucc) ⦃p q : graphD23.Node i.succ⦄,
      p ∈ graphD23.children i u → q ∈ graphD23.children i u → p < q → IsUnit (x i q - x i p) :=
    fun i u _ _ hp hq hpq ↦
      graphD23.isUnit_sub_of_injOn_children x (graphD23_injOn_children x hx0 hx1) i u hp hq hpq
  have hP := graphD23.projector_eq_sum_inv_newton P
    (graphD23.completeOrthogonalIdempotents_piBasisFun F) x (by decide) hunit ⟨0, by decide⟩
  have hc0 := graphD23_inv_col0 x hx0 hx1 (by decide) (by decide) (by decide)
  rw [sum_fin_eq_three (rfl : graphD23.layerCard (Fin.last 2) = 3)] at hP
  rw [hc0.1, hc0.2.1, hc0.2.2] at hP
  have hN0 : MvPolynomial.aeval (graphD23.cassGen P x)
      (graphD23.graphNewtonPoly x (by decide) 0) = 1 := by
    rw [graphD23_graphNewtonPoly]; simp
  have hN1 : MvPolynomial.aeval (graphD23.cassGen P x)
      (graphD23.graphNewtonPoly x (by decide) 1) = C₀ - x 0 0 • 1 := by
    rw [graphD23_graphNewtonPoly]; simp [C₀, Algebra.algebraMap_eq_smul_one]
  change MvPolynomial.aeval (graphD23.cassGen P x)
    (graphD23.graphNewtonPoly x (by decide) ⟨0, by decide⟩) = 1 at hN0
  change MvPolynomial.aeval (graphD23.cassGen P x)
    (graphD23.graphNewtonPoly x (by decide) ⟨1, by decide⟩) = C₀ - x 0 0 • 1 at hN1
  rw [hN0, hN1] at hP
  change P ⟨0, by decide⟩ = _
  rw [hP]
  have h0 : x 0 0 - x 0 1 ≠ 0 := sub_ne_zero.mpr hx0
  have h0' : x 0 1 - x 0 0 ≠ 0 := sub_ne_zero.mpr hx0.symm
  have hc₀ : ∀ j : graphD23.FinalNode, C₀ j = ![x 0 0, x 0 1, x 0 1] j :=
    graphD23_cassGen_zero x
  ext k
  rcases fin_eq3 k rfl with rfl | rfl | rfl <;>
    (simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      zero_smul, hc₀]; dsimp; field_simp; ring)

/-- Projector expansion $P_{T_2} = 1 - P_{T_1} - P_{T_3}$ in the CASS algebra (§4.3, L2431). -/
theorem graphD23_projector_T2 {F : Type*} [Field F] :
    let P := Pi.basisFun F graphD23.FinalNode
    P ⟨1, by decide⟩ = 1 - P ⟨0, by decide⟩ - P ⟨2, by decide⟩ := by
  intro P
  have hsum : (∑ T, P T) = 1 := (graphD23.completeOrthogonalIdempotents_piBasisFun F).complete
  rw [sum_fin_eq_three (rfl : graphD23.layerCard (Fin.last 2) = 3)] at hsum
  change P ⟨1, by decide⟩ = 1 - P ⟨0, by decide⟩ - P ⟨2, by decide⟩
  rw [← hsum]
  ring

end ProjectorExampleD23

/-! ### 2. §3.5 `fig:k2` & Appendix A.1 Running Example `graphD247` (`D = (2, 4, 7)`) -/

section ExampleD247

/-- Three-layer degeneracy graph with $D = (2, 4, 7)$, $p_1 = [2, 2]$, $c_2 = [2, 1, 2, 2]$
(`fig:k2`, Appendix `app:D247`). -/
@[expose] def graphD247 : DegeneracyGraph 3 :=
  DegeneracyGraph.ofChildCounts ![1, 2, 4, 7] rfl ![[2], [2, 2], [2, 1, 2, 2]]
    (by decide) (by decide) (by decide)

private theorem graphD247_parent_zero (v : graphD247.Node 1) :
    graphD247.parent 0 v = ⟨0, by decide⟩ :=
  (graphD247.eq_root (graphD247.parent 0 v)).trans (graphD247.eq_root 0).symm

private theorem graphD247_parent_one (v : graphD247.Node 2) :
    graphD247.parent 1 v = if v.1 < 2 then ⟨0, by decide⟩ else ⟨1, by decide⟩ := by
  rcases fin_eq4 v rfl with rfl | rfl | rfl | rfl <;> exact parent_ofChildCounts_eq (by decide)

private theorem graphD247_parent_two (v : graphD247.Node 3) :
    graphD247.parent 2 v =
      if v.1 < 2 then ⟨0, by decide⟩ else if v.1 = 2 then ⟨1, by decide⟩
      else if v.1 < 5 then ⟨2, by decide⟩ else ⟨3, by decide⟩ := by
  fin_cases v <;> exact parent_ofChildCounts_eq (by decide)

private theorem graphD247_children_zero (u : graphD247.Node 0) :
    graphD247.children 0 u = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
  obtain rfl : u = 0 := Subsingleton.elim _ _
  exact children_eq_of_parent_eq graphD247 0 _ graphD247_parent_zero _ _ (by decide)

private theorem graphD247_children_one (u : graphD247.Node 1) :
    graphD247.children 1 u =
      if u.1 = 0 then {⟨0, by decide⟩, ⟨1, by decide⟩}
      else {⟨2, by decide⟩, ⟨3, by decide⟩} := by
  rcases fin_eq2 u rfl with rfl | rfl <;>
    exact children_eq_of_parent_eq graphD247 1 _ graphD247_parent_one _ _ (by decide)

private theorem graphD247_children_two (u : graphD247.Node 2) :
    graphD247.children 2 u =
      if u.1 = 0 then {0, 1} else if u.1 = 1 then {2}
      else if u.1 = 2 then {3, 4} else {5, 6} := by
  rcases fin_eq4 u rfl with rfl | rfl | rfl | rfl <;>
    exact children_eq_of_parent_eq graphD247 2 _ graphD247_parent_two _ _ (by decide)

private theorem graphD247_card_children_two (w : graphD247.Node 2) :
    (graphD247.children 2 w).card = if w.1 = 1 then 1 else 2 := by
  rcases fin_eq4 w rfl with rfl | rfl | rfl | rfl <;>
    exact (DegeneracyGraph.card_children_ofChildCounts _ _ _ _ _ _ 2 _).trans rfl

private theorem graphD247_partitionRowLen (u : graphD247.Node 1) (r : ℕ+) :
    graphD247.partitionRowLen (by decide) u r =
      if u.1 = 0 then (if (r : ℕ) = 1 then 2 else if (r : ℕ) = 2 then 1 else 0)
      else (if (r : ℕ) ≤ 2 then 2 else 0) := by
  rw [DegeneracyGraph.partitionRowLen_def]
  change ((graphD247.children 1 u).filter fun w ↦
    (r : ℕ) ≤ (graphD247.children 2 w).card).card = _
  simp_rw [graphD247_card_children_two]; have hr := r.pos
  rcases fin_eq2 u rfl with rfl | rfl <;> [
    (rw [show graphD247.children 1 0 = {⟨0, by decide⟩, ⟨1, by decide⟩} from
        (graphD247_children_one 0).trans rfl, card_filter_pair (by decide),
      show (0 : graphD247.Node 1).1 = 0 from rfl]; dsimp);
    (rw [show graphD247.children 1 1 = {⟨2, by decide⟩, ⟨3, by decide⟩} from
        (graphD247_children_one 1).trans rfl, card_filter_pair (by decide),
      show (1 : graphD247.Node 1).1 = 1 from rfl]; dsimp)] <;>
    (split_ifs; all_goals omega)

/-- 2D Young diagram $(2, 1)$ (size $3$) of node $0 \in V_1$ of `graphD247` (`fig:k2`). -/
theorem graphD247_nodeYoungDiagram2D_zero :
    graphD247.nodeYoungDiagram2D (by decide) 0 = YoungDiagram.ofRowLens [2, 1] (by decide) := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, graphD247.mem_nodeYoungDiagram2D_iff,
    YoungDiagram.mem_ofRowLens, graphD247_partitionRowLen,
    show (0 : graphD247.Node 1).1 = 0 from rfl, ite_eq_left rfl]
  rcases i with _ | _ | i <;> simp [Nat.succPNat_coe]

/-- 2D Young diagram $(2, 2)$ (size $4$) of node $1 \in V_1$ of `graphD247` (`fig:k2`). -/
theorem graphD247_nodeYoungDiagram2D_one :
    graphD247.nodeYoungDiagram2D (by decide) 1 = YoungDiagram.ofRowLens [2, 2] (by decide) := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, graphD247.mem_nodeYoungDiagram2D_iff,
    YoungDiagram.mem_ofRowLens, graphD247_partitionRowLen,
    show (1 : graphD247.Node 1).1 = 1 from rfl, ite_eq_right Nat.one_ne_zero]
  rcases i with _ | _ | i <;> simp [Nat.succPNat_coe]

theorem graphD247_card_nodeYoungDiagram2D :
    (graphD247.nodeYoungDiagram2D (by decide) 0).card = 3 ∧
      (graphD247.nodeYoungDiagram2D (by decide) 1).card = 4 := by
  rw [graphD247_nodeYoungDiagram2D_zero, graphD247_nodeYoungDiagram2D_one]
  decide

/-- Layer-1 sibling exponent $\mathrm{Exp}(1, 0, 1) = 3$ for `graphD247` (`fig:k2`, `app:D247`). -/
theorem graphD247_siblingExp_layer1 :
    graphD247.siblingExp 0 0 1
      ((graphD247.siblings_iff).mpr ((graphD247.eq_root _).trans (graphD247.eq_root _).symm))
      (by decide) = 3 := by
  refine (graphD247.siblingExp_two_before_last (by decide) 0 1 _ (by decide)).trans ?_
  refine (sum_Icc_pnat_nat rfl _ (fun r ↦ min
    (if r = 1 then 2 else if r = 2 then 1 else 0) (if r ≤ 2 then 2 else 0)) fun r ↦ ?_).trans
    (by decide)
  have hc (u : graphD247.Node (antepenultStep (L := 3) (by decide)).succ) :=
    (graphD247_partitionRowLen (graphD247.castNode (by ext; simp) u) r).trans (by rw [castNode_val])
  rw [hc 0, hc 1]; rfl

/-- Layer-2 sibling exponents $\mathrm{Exp}(2, 0, 1) = 1$ and $\mathrm{Exp}(2, 2, 3) = 2$ for
`graphD247` (`fig:k2`, `app:D247`). -/
theorem graphD247_siblingExp_layer2 :
    graphD247.siblingExp 1 0 1
      ((graphD247.siblings_iff).mpr (by rw [graphD247_parent_one, graphD247_parent_one]; decide))
      (by decide) = 1 ∧
    graphD247.siblingExp 1 2 3
      ((graphD247.siblings_iff).mpr (by rw [graphD247_parent_one, graphD247_parent_one]; decide))
      (by decide) = 2 := by
  have hc (u : graphD247.Node (penultStep (L := 3) (by decide)).succ) :=
    (graphD247_card_children_two (graphD247.castNode (by ext; simp) u)).trans (by rw [castNode_val])
  exact ⟨(graphD247.siblingExp_penultimate (by decide) 0 1 _ (by decide)).trans
    ((congrArg₂ min (hc 0) (hc 1)).trans (by decide)),
   (graphD247.siblingExp_penultimate (by decide) 2 3 _ (by decide)).trans
    ((congrArg₂ min (hc 2) (hc 3)).trans (by decide))⟩

/-- Layer-3 sibling exponents for `graphD247`: every sibling pair (in particular `(0, 1)`,
`(3, 4)`, `(5, 6)`) has exponent $1$ (`fig:k2`, `app:D247`). -/
theorem graphD247_siblingExp_layer3 (p q : graphD247.Node 3)
    (hpq : graphD247.Siblings 2 p q) (hlt : p < q) :
    graphD247.siblingExp 2 p q hpq hlt = 1 :=
  graphD247.siblingExp_of_succ_eq 2 rfl p q hpq hlt

theorem graphD247_siblingExp_layer3_pairs :
    graphD247.siblingExp 2 0 1
      ((graphD247.siblings_iff).mpr (by rw [graphD247_parent_two, graphD247_parent_two]; decide))
      (by decide) = 1 ∧
    graphD247.siblingExp 2 3 4
      ((graphD247.siblings_iff).mpr (by rw [graphD247_parent_two, graphD247_parent_two]; decide))
      (by decide) = 1 ∧
    graphD247.siblingExp 2 5 6
      ((graphD247.siblings_iff).mpr (by rw [graphD247_parent_two, graphD247_parent_two]; decide))
      (by decide) = 1 :=
  ⟨graphD247_siblingExp_layer3 0 1 _ _, graphD247_siblingExp_layer3 3 4 _ _,
   graphD247_siblingExp_layer3 5 6 _ _⟩

/-- Explicit Kemp–Ramgoolam determinant formula for `graphD247` (`sec:youngexamples`, `app:D247`)
over any commutative ring $R$. -/
theorem det_graphD247_monomialEvalMatrix {R : Type*} [CommRing R] (x : graphD247.Eigenvalues R) :
    (graphD247.monomialEvalMatrix x (by decide)).det =
      (x 0 1 - x 0 0) ^ 3 * (x 1 1 - x 1 0) * (x 1 3 - x 1 2) ^ 2 *
        (x 2 1 - x 2 0) * (x 2 4 - x 2 3) * (x 2 6 - x 2 5) := by
  rw [graphD247.det_monomialEvalMatrix x (by decide), Fin.prod_univ_three]
  have hL0 : (∏ u : graphD247.Node 0,
      ∏ p ∈ (graphD247.children 0 u).attach,
        ∏ q ∈ ((graphD247.children 0 u).filter (p.1 < ·)).attach,
          (x 0 q.1 - x 0 p.1) ^ (graphD247.siblingExp 0 p.1 q.1 (graphD247.siblings_iff.mpr
            ((graphD247.mem_children_iff.mp p.2).trans (graphD247.mem_children_iff.mp
              (Finset.mem_filter.mp q.2).1).symm)) (Finset.mem_filter.mp q.2).2)) =
      (x 0 1 - x 0 0) ^ 3 := by
    rw [Fintype.prod_eq_single (0 : graphD247.Node 0)
      (fun u hu ↦ absurd (Subsingleton.elim u 0) hu)]
    have hch : graphD247.children 0 (0 : graphD247.Node 0) = {0, 1} :=
      graphD247_children_zero 0
    rw [prod_attach_pair_congr (fun p q ↦ (x 0 q - x 0 p) ^ 3) _ (fun p q ↦ by
      have hp : p.1 ∈ ({0, 1} : Finset (graphD247.Node 1)) := hch ▸ p.2
      have hq : q.1 ∈ ({0, 1} : Finset (graphD247.Node 1)) := hch ▸ (Finset.mem_filter.mp q.2).1
      have hlt : p.1.1 < q.1.1 := (Finset.mem_filter.mp q.2).2
      have hp0 : p.1 = 0 := by
        rcases Finset.mem_insert.mp hp with h | h
        · exact h
        · have hp1 : p.1.1 = 1 := congrArg Fin.val (Finset.mem_singleton.mp h)
          rcases Finset.mem_insert.mp hq with h' | h'
          · have hq0 : q.1.1 = 0 := congrArg Fin.val h'; omega
          · have hq1 : q.1.1 = 1 := congrArg Fin.val (Finset.mem_singleton.mp h'); omega
      have hq1 : q.1 = 1 := by
        have hp0' : p.1.1 = 0 := congrArg Fin.val hp0
        rcases Finset.mem_insert.mp hq with h' | h'
        · have hq0 : q.1.1 = 0 := congrArg Fin.val h'; omega
        · exact Finset.mem_singleton.mp h'
      exact congrArg (fun k ↦ (x 0 q.1 - x 0 p.1) ^ k)
        ((siblingExp_congr hp0 hq1 _ _ ((graphD247.siblings_iff).mpr
          ((graphD247.eq_root _).trans (graphD247.eq_root _).symm)) (by decide)).trans
          graphD247_siblingExp_layer1))]
    rw [hch, prod_ordered_pair (by decide)]
  have hL1 : (∏ u : graphD247.Node 1,
      ∏ p ∈ (graphD247.children 1 u).attach,
        ∏ q ∈ ((graphD247.children 1 u).filter (p.1 < ·)).attach,
          (x 1 q.1 - x 1 p.1) ^ (graphD247.siblingExp 1 p.1 q.1 (graphD247.siblings_iff.mpr
            ((graphD247.mem_children_iff.mp p.2).trans (graphD247.mem_children_iff.mp
              (Finset.mem_filter.mp q.2).1).symm)) (Finset.mem_filter.mp q.2).2)) =
      (x 1 1 - x 1 0) * (x 1 3 - x 1 2) ^ 2 := by
    rw [prod_fin_eq_two (rfl : graphD247.layerCard 1 = 2)]
    have h0 : (∏ p ∈ (graphD247.children 1 ⟨0, by decide⟩).attach,
        ∏ q ∈ ((graphD247.children 1 ⟨0, by decide⟩).filter (p.1 < ·)).attach,
          (x 1 q.1 - x 1 p.1) ^ (graphD247.siblingExp 1 p.1 q.1 (graphD247.siblings_iff.mpr
            ((graphD247.mem_children_iff.mp p.2).trans (graphD247.mem_children_iff.mp
              (Finset.mem_filter.mp q.2).1).symm)) (Finset.mem_filter.mp q.2).2)) =
        x 1 1 - x 1 0 := by
      have hch : graphD247.children 1 ⟨0, by decide⟩ = {0, 1} :=
        (graphD247_children_one ⟨0, by decide⟩).trans rfl
      rw [prod_attach_pair_congr (fun p q ↦ x 1 q - x 1 p) _ (fun p q ↦ by
        have hp : p.1 ∈ ({0, 1} : Finset (graphD247.Node 2)) := hch ▸ p.2
        have hq : q.1 ∈ ({0, 1} : Finset (graphD247.Node 2)) :=
          hch ▸ (Finset.mem_filter.mp q.2).1
        have hlt : p.1.1 < q.1.1 := (Finset.mem_filter.mp q.2).2
        have hp0 : p.1 = 0 := by
          rcases Finset.mem_insert.mp hp with h | h
          · exact h
          · have hp1 : p.1.1 = 1 := congrArg Fin.val (Finset.mem_singleton.mp h)
            rcases Finset.mem_insert.mp hq with h' | h'
            · have hq0 : q.1.1 = 0 := congrArg Fin.val h'; omega
            · have hq1 : q.1.1 = 1 := congrArg Fin.val (Finset.mem_singleton.mp h'); omega
        have hq1 : q.1 = 1 := by
          have hp0' : p.1.1 = 0 := congrArg Fin.val hp0
          rcases Finset.mem_insert.mp hq with h' | h'
          · have hq0 : q.1.1 = 0 := congrArg Fin.val h'; omega
          · exact Finset.mem_singleton.mp h'
        exact (congrArg (fun k ↦ (x 1 q.1 - x 1 p.1) ^ k)
          ((siblingExp_congr hp0 hq1 _ _ ((graphD247.siblings_iff).mpr
            (by rw [graphD247_parent_one, graphD247_parent_one]; decide))
            (by decide)).trans graphD247_siblingExp_layer2.1)).trans (pow_one _))]
      rw [hch, prod_ordered_pair (by decide)]
    have h1 : (∏ p ∈ (graphD247.children 1 ⟨1, by decide⟩).attach,
        ∏ q ∈ ((graphD247.children 1 ⟨1, by decide⟩).filter (p.1 < ·)).attach,
          (x 1 q.1 - x 1 p.1) ^ (graphD247.siblingExp 1 p.1 q.1 (graphD247.siblings_iff.mpr
            ((graphD247.mem_children_iff.mp p.2).trans (graphD247.mem_children_iff.mp
              (Finset.mem_filter.mp q.2).1).symm)) (Finset.mem_filter.mp q.2).2)) =
        (x 1 3 - x 1 2) ^ 2 := by
      have hch : graphD247.children 1 ⟨1, by decide⟩ = {2, 3} :=
        (graphD247_children_one ⟨1, by decide⟩).trans rfl
      rw [prod_attach_pair_congr (fun p q ↦ (x 1 q - x 1 p) ^ 2) _ (fun p q ↦ by
        have hp : p.1 ∈ ({2, 3} : Finset (graphD247.Node 2)) := hch ▸ p.2
        have hq : q.1 ∈ ({2, 3} : Finset (graphD247.Node 2)) :=
          hch ▸ (Finset.mem_filter.mp q.2).1
        have hlt : p.1.1 < q.1.1 := (Finset.mem_filter.mp q.2).2
        have hp2 : p.1 = 2 := by
          rcases Finset.mem_insert.mp hp with h | h
          · exact h
          · have hp3 : p.1.1 = 3 := congrArg Fin.val (Finset.mem_singleton.mp h)
            rcases Finset.mem_insert.mp hq with h' | h'
            · have hq2 : q.1.1 = 2 := congrArg Fin.val h'; omega
            · have hq3 : q.1.1 = 3 := congrArg Fin.val (Finset.mem_singleton.mp h'); omega
        have hq3 : q.1 = 3 := by
          have hp2' : p.1.1 = 2 := congrArg Fin.val hp2
          rcases Finset.mem_insert.mp hq with h' | h'
          · have hq2 : q.1.1 = 2 := congrArg Fin.val h'; omega
          · exact Finset.mem_singleton.mp h'
        exact congrArg (fun k ↦ (x 1 q.1 - x 1 p.1) ^ k)
          ((siblingExp_congr hp2 hq3 _ _ ((graphD247.siblings_iff).mpr
            (by rw [graphD247_parent_one, graphD247_parent_one]; decide))
            (by decide)).trans graphD247_siblingExp_layer2.2))]
      rw [hch, prod_ordered_pair (by decide)]
    exact congrArg₂ (· * ·) h0 h1
  have hL2 : (∏ u : graphD247.Node 2,
      ∏ p ∈ (graphD247.children 2 u).attach,
        ∏ q ∈ ((graphD247.children 2 u).filter (p.1 < ·)).attach,
          (x 2 q.1 - x 2 p.1) ^ (graphD247.siblingExp 2 p.1 q.1 (graphD247.siblings_iff.mpr
            ((graphD247.mem_children_iff.mp p.2).trans (graphD247.mem_children_iff.mp
              (Finset.mem_filter.mp q.2).1).symm)) (Finset.mem_filter.mp q.2).2)) =
      (x 2 1 - x 2 0) * (x 2 4 - x 2 3) * (x 2 6 - x 2 5) := by
    have hs (u : graphD247.Node 2) : (∏ p ∈ (graphD247.children 2 u).attach,
        ∏ q ∈ ((graphD247.children 2 u).filter (p.1 < ·)).attach,
          (x 2 q.1 - x 2 p.1) ^ (graphD247.siblingExp 2 p.1 q.1 (graphD247.siblings_iff.mpr
            ((graphD247.mem_children_iff.mp p.2).trans (graphD247.mem_children_iff.mp
              (Finset.mem_filter.mp q.2).1).symm)) (Finset.mem_filter.mp q.2).2)) =
        ∏ p ∈ graphD247.children 2 u, ∏ q ∈ (graphD247.children 2 u).filter (p < ·),
          (x 2 q - x 2 p) :=
      prod_attach_pair_congr (fun p q ↦ x 2 q - x 2 p) _ fun p q ↦ by
        rw [graphD247_siblingExp_layer3, pow_one]
    rw [Finset.prod_congr rfl fun u _ ↦ hs u,
      prod_fin_eq_four (rfl : graphD247.layerCard 2 = 4)]
    simp only [graphD247_children_two,
      ite_true, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
      ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_right (by decide : (2 : ℕ) ≠ 1),
      ite_eq_right (by decide : (3 : ℕ) ≠ 0), ite_eq_right (by decide : (3 : ℕ) ≠ 1),
      ite_eq_right (by decide : (3 : ℕ) ≠ 2)]
    rw [prod_ordered_pair (by decide), prod_ordered_singleton,
      prod_ordered_pair (by decide), prod_ordered_pair (by decide)]
    ring
  change (∏ u : graphD247.Node 0, _) * (∏ u : graphD247.Node 1, _) *
      (∏ u : graphD247.Node 2, _) = _
  rw [hL0, hL1, hL2]
  ring

/-- Determinant of the Newton evaluation matrix of `graphD247` (`app:D247` Step 5, L2689). -/
theorem det_graphD247_newtonEvalMatrix {R : Type*} [CommRing R] (x : graphD247.Eigenvalues R) :
    (graphD247.newtonEvalMatrix x (by decide)).det =
      (x 0 1 - x 0 0) ^ 3 * (x 1 1 - x 1 0) * (x 1 3 - x 1 2) ^ 2 *
        (x 2 1 - x 2 0) * (x 2 4 - x 2 3) * (x 2 6 - x 2 5) :=
  (graphD247.det_monomialEvalMatrix_eq_det_newtonEvalMatrix x (by decide)).symm.trans
    (det_graphD247_monomialEvalMatrix x)

end ExampleD247

/-! ### 3. Appendix A.2 Example `graphD410` (`D = (4, 10)`, `p₁ = [2, 2, 3, 3]`) -/

section ExampleD410

/-- Two-layer degeneracy graph with $D = (4, 10)$, $p_1 = [2, 2, 3, 3]$ (`sec:youngexamples`,
Appendix `app:D410`). -/
@[expose] def graphD410 : DegeneracyGraph 2 :=
  DegeneracyGraph.ofChildCounts ![1, 4, 10] rfl ![[4], [2, 2, 3, 3]]
    (by decide) (by decide) (by decide)

private def d410Blk (k : ℕ) : ℕ :=
  if k < 2 then 0 else if k < 4 then 1 else if k < 7 then 2 else 3

private theorem graphD410_parent_zero (v : graphD410.Node 1) :
    graphD410.parent 0 v = ⟨0, by decide⟩ :=
  (graphD410.eq_root (graphD410.parent 0 v)).trans (graphD410.eq_root 0).symm

private theorem graphD410_parent_one (v : graphD410.Node 2) :
    graphD410.parent 1 v = ⟨d410Blk v.1, by fin_cases v <;> decide⟩ :=
  parent_ofChildCounts_eq (by fin_cases v <;> decide)

private theorem graphD410_children_zero (u : graphD410.Node 0) :
    graphD410.children 0 u = Finset.univ := by
  obtain rfl : u = 0 := Subsingleton.elim _ _
  exact children_eq_of_parent_eq graphD410 0 _ graphD410_parent_zero _ _ (by decide)

private theorem graphD410_children_one (u : graphD410.Node 1) :
    graphD410.children 1 u =
      if u.1 = 0 then {0, 1}
      else if u.1 = 1 then {2, 3}
      else if u.1 = 2 then {4, 5, 6}
      else {7, 8, 9} := by
  rcases fin_eq4 u rfl with rfl | rfl | rfl | rfl <;>
    exact children_eq_of_parent_eq graphD410 1 _ graphD410_parent_one _ _ (by decide)

private theorem graphD410_card_children_one (u : graphD410.Node 1) :
    (graphD410.children 1 u).card = if u.1 < 2 then 2 else 3 := by
  rcases fin_eq4 u rfl with rfl | rfl | rfl | rfl <;>
    exact (DegeneracyGraph.card_children_ofChildCounts _ _ _ _ _ _ 1 _).trans rfl

/-- Surviving sets $R_1(d_2) = S^{(1)}_{[d_2]}$ for `graphD410`: $\mathrm{univ}$ for $d_2 \le 2$,
$\{2, 3\}$ for $d_2 = 3$, and $\emptyset$ for $d_2 \ge 4$ (`eq:R1D410`). -/
theorem graphD410_survivingSet_one (d : Fin 1 → ℕ+) :
    graphD410.survivingSet 1 d =
      if (d 0 : ℕ) ≤ 2 then Finset.univ else if (d 0 : ℕ) = 3 then {2, 3} else ∅ := by
  ext u
  refine (graphD410.mem_survivingSet_penultimate (hL := by decide) d u).trans ?_
  rw [contHead_apply]
  change (d 0 : ℕ) ≤ (graphD410.children 1 u).card ↔ _
  rw [graphD410_card_children_one]
  rcases fin_eq4 u rfl with rfl | rfl | rfl | rfl
  · change (d 0 : ℕ) ≤ (if (0 : ℕ) < 2 then 2 else 3) ↔ _
    rw [ite_eq_left (by decide)]
    split_ifs with h1 h2
    · exact iff_of_true h1 (Finset.mem_univ _)
    · exact iff_of_false (by omega) (by decide)
    · exact iff_of_false (by omega) (Finset.notMem_empty _)
  · change (d 0 : ℕ) ≤ (if (1 : ℕ) < 2 then 2 else 3) ↔ _
    rw [ite_eq_left (by decide)]
    split_ifs with h1 h2
    · exact iff_of_true h1 (Finset.mem_univ _)
    · exact iff_of_false (by omega) (by decide)
    · exact iff_of_false (by omega) (Finset.notMem_empty _)
  · change (d 0 : ℕ) ≤ (if (2 : ℕ) < 2 then 2 else 3) ↔ _
    rw [ite_eq_right (by decide)]
    split_ifs with h1 h2
    · exact iff_of_true (by omega) (Finset.mem_univ _)
    · exact iff_of_true (by omega) (by decide)
    · exact iff_of_false (by omega) (Finset.notMem_empty _)
  · change (d 0 : ℕ) ≤ (if (3 : ℕ) < 2 then 2 else 3) ↔ _
    rw [ite_eq_right (by decide)]
    split_ifs with h1 h2
    · exact iff_of_true (by omega) (Finset.mem_univ _)
    · exact iff_of_true (by omega) (by decide)
    · exact iff_of_false (by omega) (Finset.notMem_empty _)

theorem graphD410_admissibleChildren_zero (d : Fin 1 → ℕ+) :
    graphD410.admissibleChildren 0 graphD410.root d =
      if (d 0 : ℕ) ≤ 2 then Finset.univ else if (d 0 : ℕ) = 3 then {2, 3} else ∅ :=
  (graphD410.admissibleChildren_zero (hL := by decide) graphD410.root d).trans
    (graphD410_survivingSet_one d)

theorem graphD410_card_admissibleChildren_zero (d : Fin 1 → ℕ+) :
    (graphD410.admissibleChildren 0 graphD410.root d).card =
      if (d 0 : ℕ) ≤ 2 then 4 else if (d 0 : ℕ) = 3 then 2 else 0 := by
  rw [graphD410_admissibleChildren_zero]
  split_ifs <;> decide

/-- Layer-1 sibling exponents for `graphD410`: exponent $3$ for $(2, 3)$ and $2$ for all other
ordered pairs $p < q$ in $V_1$ (`sec:youngexamples`, `app:D410`). -/
theorem graphD410_siblingExp_layer1 (p q : graphD410.Node 1)
    (hpq : graphD410.Siblings 0 p q) (hlt : p < q) :
    graphD410.siblingExp 0 p q hpq hlt = if p = 2 ∧ q = 3 then 3 else 2 := by
  refine (graphD410.siblingExp_penultimate (by decide) p q hpq hlt).trans ?_
  have hc (u : graphD410.Node (penultStep (L := 2) (by decide)).succ) :
      (graphD410.children (lastStep (L := 2) (by decide))
        (graphD410.castNode (by ext; simp) u)).card = if u.1 < 2 then 2 else 3 := by
    have hs : (penultStep (L := 2) (by decide)).succ = 1 := by ext; decide
    have hl : (lastStep (L := 2) (by decide)) = 1 := by ext; decide
    have h2 := graphD410_card_children_one (graphD410.castNode hs u)
    rw [castNode_val] at h2
    exact (card_children_cast_eq graphD410 hl (by ext; simp) hs u).trans h2
  rw [hc p, hc q]
  rcases fin_eq4 p rfl with rfl | rfl | rfl | rfl <;>
    rcases fin_eq4 q rfl with rfl | rfl | rfl | rfl <;>
    first | exact absurd hlt (by decide) | decide

/-- Layer-2 sibling exponents for `graphD410`: every sibling pair has exponent $1$ (`app:D410`). -/
theorem graphD410_siblingExp_layer2 (p q : graphD410.Node 2)
    (hpq : graphD410.Siblings 1 p q) (hlt : p < q) :
    graphD410.siblingExp 1 p q hpq hlt = 1 :=
  graphD410.siblingExp_of_succ_eq 1 rfl p q hpq hlt

/-- Explicit Kemp–Ramgoolam determinant formula for `graphD410` (`eq:detD410`, L3106) over any
commutative ring $R$. -/
theorem det_graphD410_monomialEvalMatrix {R : Type*} [CommRing R] (x : graphD410.Eigenvalues R) :
    (graphD410.monomialEvalMatrix x (by decide)).det =
      (x 1 1 - x 1 0) * (x 1 3 - x 1 2) *
        ((x 1 5 - x 1 4) * (x 1 6 - x 1 4) * (x 1 6 - x 1 5)) *
        ((x 1 8 - x 1 7) * (x 1 9 - x 1 7) * (x 1 9 - x 1 8)) *
        ((∏ p : graphD410.Node 1, ∏ q ∈ (Finset.univ : Finset (graphD410.Node 1)).filter (p < ·),
          (x 0 q - x 0 p)) ^ 2 * (x 0 3 - x 0 2)) := by
  rw [graphD410.det_monomialEvalMatrix x (by decide), Fin.prod_univ_two]
  have hL0 : (∏ u : graphD410.Node 0,
      ∏ p ∈ (graphD410.children 0 u).attach,
        ∏ q ∈ ((graphD410.children 0 u).filter (p.1 < ·)).attach,
          (x 0 q.1 - x 0 p.1) ^ (graphD410.siblingExp 0 p.1 q.1 (graphD410.siblings_iff.mpr
            ((graphD410.mem_children_iff.mp p.2).trans (graphD410.mem_children_iff.mp
              (Finset.mem_filter.mp q.2).1).symm)) (Finset.mem_filter.mp q.2).2)) =
      (∏ p : graphD410.Node 1, ∏ q ∈ (Finset.univ : Finset (graphD410.Node 1)).filter (p < ·),
        (x 0 q - x 0 p)) ^ 2 * (x 0 3 - x 0 2) := by
    rw [Fintype.prod_eq_single (0 : graphD410.Node 0)
      (fun u hu ↦ absurd (Subsingleton.elim u 0) hu)]
    have hch : graphD410.children 0 (0 : graphD410.Node 0) = Finset.univ :=
      graphD410_children_zero 0
    rw [prod_attach_pair_congr
      (fun p q ↦ (x 0 q - x 0 p) ^ (if p = 2 ∧ q = 3 then 3 else 2)) _ (fun p q ↦ by
        rw [graphD410_siblingExp_layer1]), hch]
    have hf0 : (Finset.univ : Finset (graphD410.Node 1)).filter ((0 : graphD410.Node 1) < ·) =
        {1, 2, 3} := by decide
    have hf1 : (Finset.univ : Finset (graphD410.Node 1)).filter ((1 : graphD410.Node 1) < ·) =
        {2, 3} := by decide
    have hf2 : (Finset.univ : Finset (graphD410.Node 1)).filter ((2 : graphD410.Node 1) < ·) =
        {3} := by decide
    have hf3 : (Finset.univ : Finset (graphD410.Node 1)).filter ((3 : graphD410.Node 1) < ·) =
        ∅ := by decide
    have h4 : graphD410.layerCard 1 = 4 := rfl
    change (∏ p : graphD410.Node 1,
      ∏ q ∈ (Finset.univ : Finset (graphD410.Node 1)).filter (p < ·),
        (x 0 q - x 0 p) ^ (if p = 2 ∧ q = 3 then 3 else 2)) = _
    rw [prod_fin_eq_four h4, prod_fin_eq_four h4]
    have h0' : (⟨0, by rw [h4]; decide⟩ : graphD410.Node 1) = 0 := rfl
    have h1' : (⟨1, by rw [h4]; decide⟩ : graphD410.Node 1) = 1 := rfl
    have h2' : (⟨2, by rw [h4]; decide⟩ : graphD410.Node 1) = 2 := rfl
    have h3' : (⟨3, by rw [h4]; decide⟩ : graphD410.Node 1) = 3 := rfl
    have h01 : (0 : graphD410.Node 1) ≠ 2 := by decide
    have h12 : (1 : graphD410.Node 1) ≠ 2 := by decide
    simp only [h0', h1', h2', h3', hf0, hf1, hf2, hf3,
      Finset.prod_insert (by decide : (1 : graphD410.Node 1) ∉ ({2, 3} : Finset _)),
      Finset.prod_pair (by decide : (2 : graphD410.Node 1) ≠ 3),
      Finset.prod_singleton, Finset.prod_empty,
      h01, h12, false_and, true_and, ite_true, ite_false]
    ring
  have hL1 : (∏ u : graphD410.Node 1,
      ∏ p ∈ (graphD410.children 1 u).attach,
        ∏ q ∈ ((graphD410.children 1 u).filter (p.1 < ·)).attach,
          (x 1 q.1 - x 1 p.1) ^ (graphD410.siblingExp 1 p.1 q.1 (graphD410.siblings_iff.mpr
            ((graphD410.mem_children_iff.mp p.2).trans (graphD410.mem_children_iff.mp
              (Finset.mem_filter.mp q.2).1).symm)) (Finset.mem_filter.mp q.2).2)) =
      (x 1 1 - x 1 0) * (x 1 3 - x 1 2) *
        ((x 1 5 - x 1 4) * (x 1 6 - x 1 4) * (x 1 6 - x 1 5)) *
        ((x 1 8 - x 1 7) * (x 1 9 - x 1 7) * (x 1 9 - x 1 8)) := by
    have hs (u : graphD410.Node 1) : (∏ p ∈ (graphD410.children 1 u).attach,
        ∏ q ∈ ((graphD410.children 1 u).filter (p.1 < ·)).attach,
          (x 1 q.1 - x 1 p.1) ^ (graphD410.siblingExp 1 p.1 q.1 (graphD410.siblings_iff.mpr
            ((graphD410.mem_children_iff.mp p.2).trans (graphD410.mem_children_iff.mp
              (Finset.mem_filter.mp q.2).1).symm)) (Finset.mem_filter.mp q.2).2)) =
        ∏ p ∈ graphD410.children 1 u, ∏ q ∈ (graphD410.children 1 u).filter (p < ·),
          (x 1 q - x 1 p) :=
      prod_attach_pair_congr (fun p q ↦ x 1 q - x 1 p) _ fun p q ↦ by
        rw [graphD410_siblingExp_layer2, pow_one]
    rw [Finset.prod_congr rfl fun u _ ↦ hs u,
      prod_fin_eq_four (rfl : graphD410.layerCard 1 = 4)]
    simp only [graphD410_children_one,
      ite_true, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
      ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_right (by decide : (2 : ℕ) ≠ 1),
      ite_eq_right (by decide : (3 : ℕ) ≠ 0), ite_eq_right (by decide : (3 : ℕ) ≠ 1),
      ite_eq_right (by decide : (3 : ℕ) ≠ 2)]
    rw [prod_ordered_pair (by decide), prod_ordered_pair (by decide),
      prod_ordered_triple (by decide) (by decide),
      prod_ordered_triple (by decide) (by decide)]
  change (∏ u : graphD410.Node 0, _) * (∏ u : graphD410.Node 1, _) = _
  rw [hL0, hL1]
  ring

/-- Determinant of the Newton evaluation matrix of `graphD410` (`eq:detD410`, L3077). -/
theorem det_graphD410_newtonEvalMatrix {R : Type*} [CommRing R] (x : graphD410.Eigenvalues R) :
    (graphD410.newtonEvalMatrix x (by decide)).det =
      (x 1 1 - x 1 0) * (x 1 3 - x 1 2) *
        ((x 1 5 - x 1 4) * (x 1 6 - x 1 4) * (x 1 6 - x 1 5)) *
        ((x 1 8 - x 1 7) * (x 1 9 - x 1 7) * (x 1 9 - x 1 8)) *
        ((∏ p : graphD410.Node 1, ∏ q ∈ (Finset.univ : Finset (graphD410.Node 1)).filter (p < ·),
          (x 0 q - x 0 p)) ^ 2 * (x 0 3 - x 0 2)) :=
  (graphD410.det_monomialEvalMatrix_eq_det_newtonEvalMatrix x (by decide)).symm.trans
    (det_graphD410_monomialEvalMatrix x)

end ExampleD410

end Papers.arxiv_2610_20368
