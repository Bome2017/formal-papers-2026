module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, "Scott topologies on
   meet-continuous domains", arXiv:2609.21274v1, https://arxiv.org/abs/2609.21274v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21274.SemilatticeExtraction

/-!
# Complete-Lattice Input Under Standard Lean Axioms

This module unconditionally proves all three assertions of Proposition 2.4 of `arXiv:2609.21274`
under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. Every countable meet-continuous complete lattice admits a countable complete Scott test family,
   constructed via the punctured-interval tests of `SemilatticeExtraction`, Zorn maximal ideals
   avoiding a candidate upper set, and join translation.
2. If two dcpos (in fact partial orders) admit countable complete Scott test families, then the
   Scott topology on their product coincides with the product of their Scott topologies.
3. Every countable meet-continuous complete lattice has a sober Scott space, proved from (1) and (2)
   via joint continuity of binary join.

## Main declarations

- `Papers.arxiv_2609_21274.completeLattice_exists_countable_completeScottTestFamily`:
  existence of a countable complete Scott test family on any countable meet-continuous complete
  lattice.
- `Papers.arxiv_2609_21274.scott_prod_eq_of_countable_test_families`:
  finite-product Scott-topology coincidence from countable complete Scott test families.
- `Papers.arxiv_2609_21274.completeLattice_quasiSober`: sobriety of the Scott space of any
  countable meet-continuous complete lattice.

## Source correspondence

- `Scott_topologies_on_meet_continuous_domains.tex`
  (`arXiv:2609.21274`):
  - `\label{def:complete-tests}`: `Order.IsCompleteScottTestFamily` (imported from
    `PaperLib.Order.Domain.MeetContinuous`)
  - `\label{prop:lattice-input}` (1):
    `Papers.arxiv_2609_21274.completeLattice_exists_countable_completeScottTestFamily`
  - `\label{prop:lattice-input}` (2):
    `Papers.arxiv_2609_21274.scott_prod_eq_of_countable_test_families`
  - `\label{prop:lattice-input}` (3):
    `Papers.arxiv_2609_21274.completeLattice_quasiSober`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21274

open Set Topology

/-! ### Section 2: Complete-Lattice Input -/

/-- Every countable meet-continuous complete lattice admits a countable family of directed sets
complete for Scott openness. -/
theorem completeLattice_exists_countable_completeScottTestFamily {L : Type*} [CompleteLattice L]
    [Order.IsMeetContinuousDcpo L] [Countable L] :
    ∃ 𝒟 : Set (Set L), 𝒟.Countable ∧ Order.IsCompleteScottTestFamily 𝒟 := by
  classical
  let punctureTest (t d : L) : Set L := (fun x ↦ x ⊔ d) '' Ico (t ⊓ d) t
  let 𝒬 : Set (L × L) := {p : L × L | ¬ p.1 ≤ p.2 ∧ (Ico (p.1 ⊓ p.2) p.1).Nonempty ∧
    DirectedOn (· ≤ ·) (Ico (p.1 ⊓ p.2) p.1) ∧ IsLUB (Ico (p.1 ⊓ p.2) p.1) p.1}
  let 𝒟 : Set (Set L) := (fun p : L × L ↦ punctureTest p.1 p.2) '' 𝒬
  have h𝒟_cnt : 𝒟.Countable := (to_countable 𝒬).image _
  have h𝒟_dir : ∀ D ∈ 𝒟, D.Nonempty ∧ DirectedOn (· ≤ ·) D := by
    rintro _ ⟨⟨t, d⟩, htd, rfl⟩
    refine ⟨htd.2.1.image _, directedOn_image.mpr (htd.2.2.1.mono fun _ _ h ↦ sup_le_sup_right h d)⟩
  refine ⟨𝒟, h𝒟_cnt, Order.isCompleteScottTestFamily_iff.mpr ⟨h𝒟_dir, fun U hUup ↦ ?_⟩⟩
  let _ : TopologicalSpace L := scott L univ
  have _ : IsScott L univ := ⟨rfl⟩
  constructor
  · intro hUopen D hD u hDlub huU
    have hUinacc : DirSupInacc U :=
      dirSupInaccOn_univ.mp ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp
        hUopen).2
    exact hUinacc (h𝒟_dir D hD).1 (h𝒟_dir D hD).2 hDlub huU
  · intro htest
    rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
    refine ⟨hUup, fun S hSne hSdir u hSlub huU ↦ ?_⟩
    by_contra hSU
    have hSdisj : S ∩ U = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hxS hxU
      exact hSU ⟨x, hxS, hxU⟩
    let I₀ : Order.Ideal L :=
      { carrier := (lowerClosure S : Set L)
        lower' := (lowerClosure S).lower
        nonempty' := by
          obtain ⟨s, hs⟩ := hSne
          exact ⟨s, subset_lowerClosure hs⟩
        directed' := by
          rintro x ⟨a, haS, hxa⟩ y ⟨b, hbS, hyb⟩
          obtain ⟨c, hcS, hac, hbc⟩ := hSdir a haS b hbS
          exact ⟨c, subset_lowerClosure hcS, hxa.trans hac, hyb.trans hbc⟩ }
    have hI₀_disj : (I₀ : Set L) ∩ U = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨a, haS, hxa⟩ hxU
      have haU : a ∈ U := hUup hxa hxU
      exact (eq_empty_iff_forall_notMem.mp hSdisj) a ⟨haS, haU⟩
    let 𝔉 : Set (Order.Ideal L) := {J : Order.Ideal L | (J : Set L) ∩ U = ∅ ∧ I₀ ≤ J}
    have hchain : ∀ C ⊆ 𝔉, IsChain (· ≤ ·) C → ∃ ub ∈ 𝔉, ∀ J ∈ C, J ≤ ub := by
      intro C hC𝔉 hCchain
      rcases C.eq_empty_or_nonempty with rfl | hCne
      · exact ⟨I₀, ⟨hI₀_disj, le_rfl⟩, fun _ hJ ↦ absurd hJ (notMem_empty _)⟩
      · let ub : Order.Ideal L :=
          { carrier := ⋃ J ∈ C, (J : Set L)
            lower' := by
              rintro x y hxy hy
              obtain ⟨J, hJC, hyJ⟩ := mem_iUnion₂.mp hy
              exact mem_iUnion₂.mpr ⟨J, hJC, J.lower hxy hyJ⟩
            nonempty' := by
              obtain ⟨J, hJC⟩ := hCne
              exact ⟨⊥, mem_iUnion₂.mpr ⟨J, hJC, J.bot_mem⟩⟩
            directed' := by
              rintro x hx y hy
              obtain ⟨J₁, hJ₁C, hxJ₁⟩ := mem_iUnion₂.mp hx
              obtain ⟨J₂, hJ₂C, hyJ₂⟩ := mem_iUnion₂.mp hy
              rcases hCchain.total hJ₁C hJ₂C with h12 | h21
              · refine ⟨x ⊔ y, mem_iUnion₂.mpr ⟨J₂, hJ₂C, ?_⟩, le_sup_left, le_sup_right⟩
                exact Order.Ideal.sup_mem (Order.Ideal.mem_of_mem_of_le hxJ₁ h12) hyJ₂
              · refine ⟨x ⊔ y, mem_iUnion₂.mpr ⟨J₁, hJ₁C, ?_⟩, le_sup_left, le_sup_right⟩
                exact Order.Ideal.sup_mem hxJ₁ (Order.Ideal.mem_of_mem_of_le hyJ₂ h21) }
        refine ⟨ub, ⟨?_, ?_⟩, fun J hJC x hxJ ↦ mem_iUnion₂.mpr ⟨J, hJC, hxJ⟩⟩
        · ext x
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro hxub hxU
          obtain ⟨J, hJC, hxJ⟩ := mem_iUnion₂.mp hxub
          exact (eq_empty_iff_forall_notMem.mp (hC𝔉 hJC).1) x ⟨hxJ, hxU⟩
        · obtain ⟨J, hJC⟩ := hCne
          intro x hxI₀
          exact mem_iUnion₂.mpr ⟨J, hJC, (hC𝔉 hJC).2 hxI₀⟩
    obtain ⟨M, ⟨hMdisj, hI₀M⟩, hMmax⟩ := zorn_le₀ 𝔉 hchain
    have hM_nonprincipal : ∀ x : L, (M : Set L) ≠ Iic x := by
      intro x hMx
      have hxM : x ∈ M := by
        change x ∈ (M : Set L)
        rw [hMx]
        exact mem_Iic.mpr le_rfl
      have hSx : S ⊆ Iic x := by
        intro a haS
        rw [← hMx]
        exact hI₀M (subset_lowerClosure haS)
      have hux : u ≤ x := hSlub.2 hSx
      have hxU : x ∈ U := hUup hux huU
      exact (eq_empty_iff_forall_notMem.mp hMdisj) x ⟨hxM, hxU⟩
    obtain ⟨s, t, hsM, hst, _, hIco_ne, hIco_dir, hIco_sub, hIco_lub, htM⟩ :=
      semilattice_puncture M hM_nonprincipal
    have hM_lt : M < M ⊔ Order.Ideal.principal t :=
      Order.Ideal.lt_sup_principal_of_notMem htM
    have hnot_in : M ⊔ Order.Ideal.principal t ∉ 𝔉 := fun hmem ↦
      hM_lt.not_ge (hMmax hmem hM_lt.le)
    have hmeet : ((M ⊔ Order.Ideal.principal t : Order.Ideal L) : Set L) ∩ U ≠ ∅ := by
      intro hempty
      exact hnot_in ⟨hempty, hI₀M.trans le_sup_left⟩
    obtain ⟨y, hyMt, hyU⟩ := nonempty_iff_ne_empty.mpr hmeet
    obtain ⟨m, hmM, z, hz_le, hymz⟩ := Order.Ideal.mem_sup.mp hyMt
    have hzt : z ≤ t := Order.Ideal.mem_principal.mp hz_le
    have hmtU : m ⊔ t ∈ U := hUup (hymz.trans (sup_le_sup_left hzt m)) hyU
    let d : L := m ⊔ s
    have hdM : d ∈ M := Order.Ideal.sup_mem hmM hsM
    have htd_nle : ¬ t ≤ d := fun hle ↦ htM (M.lower hle hdM)
    have hs_le_td : s ≤ t ⊓ d := le_inf hst.le le_sup_right
    have htd_lt : t ⊓ d < t := lt_of_le_of_ne inf_le_left fun heq ↦ htd_nle (heq ▸ inf_le_right)
    have hsub_ico : Ico (t ⊓ d) t ⊆ Ico s t := fun x ⟨hx1, hx2⟩ ↦ ⟨hs_le_td.trans hx1, hx2⟩
    have hico'_ne : (Ico (t ⊓ d) t).Nonempty := ⟨t ⊓ d, le_rfl, htd_lt⟩
    have hico'_dir : DirectedOn (· ≤ ·) (Ico (t ⊓ d) t) := by
      intro x hx y hy
      obtain ⟨w, hw, hxw, hyw⟩ := hIco_dir x (hsub_ico hx) y (hsub_ico hy)
      exact ⟨w, ⟨hx.1.trans hxw, hw.2⟩, hxw, hyw⟩
    have hico'_lub : IsLUB (Ico (t ⊓ d) t) t := by
      refine ⟨fun x hx ↦ hx.2.le, fun b hb ↦ hIco_lub.2 fun w hw ↦ ?_⟩
      obtain ⟨z, hz, hwz, htdz⟩ := hIco_dir w hw (t ⊓ d) ⟨hs_le_td, htd_lt⟩
      exact hwz.trans (hb ⟨htdz, hz.2⟩)
    have htdQ : (t, d) ∈ 𝒬 := ⟨htd_nle, hico'_ne, hico'_dir, hico'_lub⟩
    have htest_mem : punctureTest t d ∈ 𝒟 := ⟨(t, d), htdQ, rfl⟩
    have htest_lub : IsLUB (punctureTest t d) (t ⊔ d) := by
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact sup_le_sup_right hx.2.le d
      · have htb : t ≤ b := hico'_lub.2 fun x hx ↦ le_sup_left.trans (hb ⟨x, hx, rfl⟩)
        have hdb : d ≤ b := by
          have hmem : (t ⊓ d) ⊔ d ∈ punctureTest t d := ⟨t ⊓ d, ⟨le_rfl, htd_lt⟩, rfl⟩
          exact le_sup_right.trans (hb hmem)
        exact sup_le htb hdb
    have htd_eq : t ⊔ d = m ⊔ t := by
      calc t ⊔ (m ⊔ s) = m ⊔ (t ⊔ s) := sup_left_comm t m s
        _ = m ⊔ t := by rw [sup_eq_left.mpr hst.le]
    have htdU : t ⊔ d ∈ U := htd_eq ▸ hmtU
    obtain ⟨w, ⟨x, hx_ico, rfl⟩, hwU⟩ := htest (punctureTest t d) htest_mem htest_lub htdU
    have hxM : x ∈ M := hIco_sub (subset_lowerClosure (hsub_ico hx_ico))
    have hxdM : x ⊔ d ∈ M := Order.Ideal.sup_mem hxM hdM
    exact (eq_empty_iff_forall_notMem.mp hMdisj) (x ⊔ d) ⟨hxdM, hwU⟩

/-- If two partial orders (in particular, dcpos) admit countable complete Scott test families,
then the Scott topology on their order product equals the product of their Scott topologies. -/
theorem scott_prod_eq_of_countable_test_families {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {𝒟P : Set (Set P)} {𝒟Q : Set (Set Q)} (h𝒟P : 𝒟P.Countable) (h𝒟Q : 𝒟Q.Countable)
    (hP : Order.IsCompleteScottTestFamily 𝒟P) (hQ : Order.IsCompleteScottTestFamily 𝒟Q) :
    scott (P × Q) univ = @instTopologicalSpaceProd P Q (scott P univ) (scott Q univ) :=
  IsScott.scott_prod_eq_of_isCompleteScottTestFamily h𝒟P h𝒟Q hP hQ

/-- Every countable meet-continuous complete lattice has a sober Scott space. -/
theorem completeLattice_quasiSober {L : Type*} [CompleteLattice L]
    [Order.IsMeetContinuousDcpo L] [Countable L] : QuasiSober (WithScott L) := by
  obtain ⟨𝒟, h𝒟cnt, h𝒟⟩ :=
    completeLattice_exists_countable_completeScottTestFamily (L := L)
  have hprod : scott (L × L) univ =
      @instTopologicalSpaceProd L L (scott L univ) (scott L univ) :=
    scott_prod_eq_of_countable_test_families h𝒟cnt h𝒟cnt h𝒟 h𝒟
  have hsup_cont : Continuous (fun p : WithScott L × WithScott L ↦
      WithScott.toScott (WithScott.ofScott p.1 ⊔ WithScott.ofScott p.2)) := by
    have hcont : @Continuous (L × L) L (scott (L × L) univ) (scott L univ)
        (fun p ↦ p.1 ⊔ p.2) := by
      let _ : TopologicalSpace (L × L) := scott (L × L) univ
      have _ : IsScott (L × L) univ := ⟨rfl⟩
      let _ : TopologicalSpace L := scott L univ
      have _ : IsScott L univ := ⟨rfl⟩
      exact (IsScott.scottContinuousOn_iff_continuous (D := univ)
        (fun _ _ _ ↦ trivial)).mp (scottContinuousOn_univ.mpr ScottContinuous.sup₂)
    rw [hprod] at hcont
    exact hcont
  refine ⟨fun {A} hAirr hAcl ↦ ?_⟩
  have hA_closed : IsClosed[scott L univ] (WithScott.toScott ⁻¹' A) := hAcl
  let _ : TopologicalSpace L := scott L univ
  have _ : IsScott L univ := ⟨rfl⟩
  have hA_low : IsLowerSet (WithScott.toScott ⁻¹' A) := IsScott.isLowerSet_of_isClosed hA_closed
  have hA_dir : DirectedOn (· ≤ ·) A := by
    intro x hxA y hyA
    refine ⟨WithScott.toScott (WithScott.ofScott x ⊔ WithScott.ofScott y), ?_,
      @le_sup_left L _ (WithScott.ofScott x) (WithScott.ofScott y),
      @le_sup_right L _ (WithScott.ofScott x) (WithScott.ofScott y)⟩
    by_contra hxyA
    have hpre_open : IsOpen ((fun p : WithScott L × WithScott L ↦
        WithScott.toScott (WithScott.ofScott p.1 ⊔ WithScott.ofScott p.2)) ⁻¹' Aᶜ) :=
      hAcl.isOpen_compl.preimage hsup_cont
    obtain ⟨U, V, hUopen, hVopen, hxU, hyV, hUV⟩ :=
      isOpen_prod_iff.mp hpre_open x y hxyA
    obtain ⟨z, hzA, hzU, hzV⟩ :=
      hAirr.isPreirreducible U V hUopen hVopen ⟨x, hxA, hxU⟩ ⟨y, hyA, hyV⟩
    have hzz_mem : WithScott.toScott (WithScott.ofScott z ⊔ WithScott.ofScott z) ∈ A := by
      simpa [sup_idem] using hzA
    exact hUV (Set.mk_mem_prod hzU hzV) hzz_mem
  have hAne : A.Nonempty := hAirr.nonempty
  let u : WithScott L := WithScott.toScott (sSup (WithScott.toScott ⁻¹' A))
  have hu_lub : IsLUB A u := by
    refine ⟨fun x hxA ↦ @le_sSup L _ (WithScott.toScott ⁻¹' A) (WithScott.ofScott x) hxA,
      fun b hb ↦ @sSup_le L _ (WithScott.toScott ⁻¹' A) (WithScott.ofScott b) fun x hx ↦ hb hx⟩
  have huA : u ∈ A := by
    have hAdsc : DirSupClosed (WithScott.toScott ⁻¹' A) :=
      IsScott.dirSupClosed_of_isClosed hA_closed
    exact hAdsc (le_rfl : WithScott.toScott ⁻¹' A ⊆ WithScott.toScott ⁻¹' A) hAne hA_dir hu_lub
  have hAu : A = closure {u} := by
    rw [IsScott.closure_singleton]
    exact subset_antisymm (fun x hxA ↦ hu_lub.1 hxA) fun x hxu ↦ hA_low hxu huA
  exact ⟨u, hAu.symm⟩

end Papers.arxiv_2609_21274
