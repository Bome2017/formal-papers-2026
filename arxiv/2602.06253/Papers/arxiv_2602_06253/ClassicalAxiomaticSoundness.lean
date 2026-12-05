module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Becker, Anupam Das, Sonia Marin,
   Paaras Padhiar, "The proof theory and semantics of second-order (intuitionistic) tense
   logic", arXiv:2602.06253 (v1), https://arxiv.org/abs/2602.06253. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06253.LabIKt2DNEInterpretation
public import Papers.arxiv_2602_06253.Semantics
import all Papers.arxiv_2602_06253.Semantics

/-!
# Classical Axiomatic Soundness of Labelled Proofs

Formalizes Section 7.5 of `arXiv:2602.06253v1`:
- translation `lem:lIKtSO+negneg` (`labKt2_to_labIKt2DNE`) from classical `LabKt2` polytree
  sequents to `LabIKt2DNE` falsity sequents;
- classical negation duality `¬ lfm u R (negCedent Δ) ↔ rfm u R Δ`
  (`kt2_neg_lfm_negCedent_iff_rfm`);
- counterexample (`not_kt2_cfm_literal`) and sharp repairs (`labKt2_neg_lfm_sound`,
  `labKt2_cfm_sound_empty_lhs`, `labKt2_cfm_sound_empty_rel`) for
  `lem:sequent-soundness-classical`;
- axiomatic soundness `prop:axiomsoundness` item 2: `labKt2_axiomatic_soundness`.
-/

namespace Papers.arxiv_2602_06253

public section

/-! ### Translation `lem:lIKtSO+negneg` (`LabKt2` → `LabIKt2DNE`) -/

private theorem treeLabKt2_to_labIKt2DNE_aux {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (h : TreeLabKt2 cut R Γ Δ) :
    ∀ x : WorldSym,
      (∀ z ∈ worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ, Connected R z x) →
      LabIKt2DNE R (Γ + negCedent Δ) ⟨x, .bot⟩ := by
  induction h with
  | @id R₀ v A hA _ =>
    intro x hx
    have hvx : Connected R₀ v x :=
      hx v (Finset.mem_union_right _ (by simp [worldSymsCedent_singleton]))
    have hswap : ({⟨v, A⟩} + negCedent {⟨v, A⟩} : Cedent) =
        ⟨v, A.neg⟩ ::ₘ ({⟨v, A⟩} + 0) := by
      rw [negCedent_singleton, add_comm, Multiset.singleton_add, add_zero]
    rw [hswap]
    exact .impL (.id hA) (labIKt2DNE_simbotrule isClosedCedent_zero Formula.isClosed_bot hvx)
  | @cut R₀ Γ₁ Γ₂ Δ₁ Δ₂ v A hc _ h1 h2 ih1 ih2 =>
    intro x hx
    let S := worldSymsRel R₀ ∪ worldSymsCedent (Γ₁ + Γ₂) ∪ worldSymsCedent (Δ₁ + Δ₂)
    have hstep1 : LabIKt2DNE R₀ (Γ₁ + negCedent Δ₁) ⟨v, A⟩ := by
      have d1 := ih1 v fun z hz => h1.isPolytreeSeq.2 z hz v
        (Finset.mem_union_right _ (by simp [worldSymsCedent_cons]))
      rw [negCedent_cons, Multiset.add_cons] at d1
      exact .dne (h1.toLabKt2.isClosed_right ⟨v, A⟩ (Multiset.mem_cons_self _ _)) (.impR d1)
    by_cases hS : S.Nonempty
    · rcases hS with ⟨w, hw⟩
      have hvw : Connected R₀ v w := by
        simp only [S, Finset.mem_union, worldSymsCedent_add] at hw
        rcases hw with (hwR | (hwG1 | hwG2)) | (hwD1 | hwD2)
        · exact h1.isPolytreeSeq.2 v (Finset.mem_union_right _ (by simp [worldSymsCedent_cons]))
            w (Finset.mem_union_left _ (Finset.mem_union_left _ hwR))
        · exact h1.isPolytreeSeq.2 v (Finset.mem_union_right _ (by simp [worldSymsCedent_cons]))
            w (Finset.mem_union_left _ (Finset.mem_union_right _ hwG1))
        · exact h2.isPolytreeSeq.2 v (Finset.mem_union_left _ (Finset.mem_union_right _
            (by simp [worldSymsCedent_cons]))) w
            (Finset.mem_union_left _ (Finset.mem_union_right _
              (by rw [worldSymsCedent_cons]; exact Finset.mem_insert_of_mem hwG2)))
        · exact h1.isPolytreeSeq.2 v (Finset.mem_union_right _ (by simp [worldSymsCedent_cons]))
            w (Finset.mem_union_right _ (by
              rw [worldSymsCedent_cons]
              exact Finset.mem_insert_of_mem hwD1))
        · exact h2.isPolytreeSeq.2 v (Finset.mem_union_left _ (Finset.mem_union_right _
            (by simp [worldSymsCedent_cons]))) w (Finset.mem_union_right _ hwD2)
      have hvx : Connected R₀ v x := hvw.trans (hx w hw)
      have hstep2 : LabIKt2DNE R₀ (⟨v, A⟩ ::ₘ (Γ₂ + negCedent Δ₂)) ⟨x, .bot⟩ := by
        rw [← Multiset.cons_add]
        exact ih2 x fun z hz => (h2.isPolytreeSeq.2 z hz v
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (by simp [worldSymsCedent_cons])))).trans hvx
      have hjoin : Γ₁ + Γ₂ + negCedent (Δ₁ + Δ₂) =
          (Γ₁ + negCedent Δ₁) + (Γ₂ + negCedent Δ₂) := by
        rw [negCedent_add]; ac_rfl
      rw [hjoin]
      exact .cut hstep1 hstep2
    · have hS0 := Finset.not_nonempty_iff_eq_empty.mp hS
      have hR0 : R₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
        have hm : a.src ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _
          (src_mem_worldSymsRel ha))
        rw [hS0] at hm; exact absurd hm (Finset.notMem_empty _)
      have hG1 : Γ₁ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun lf hlf => by
        have hm : lf.world ∈ S := Finset.mem_union_left _ (Finset.mem_union_right _
          (by rw [worldSymsCedent_add]; exact Finset.mem_union_left _
                (world_mem_worldSymsCedent hlf)))
        rw [hS0] at hm; exact absurd hm (Finset.notMem_empty _)
      have hG2 : Γ₂ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun lf hlf => by
        have hm : lf.world ∈ S := Finset.mem_union_left _ (Finset.mem_union_right _
          (by rw [worldSymsCedent_add]; exact Finset.mem_union_right _
                (world_mem_worldSymsCedent hlf)))
        rw [hS0] at hm; exact absurd hm (Finset.notMem_empty _)
      have hD1 : Δ₁ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun lf hlf => by
        have hm : lf.world ∈ S := Finset.mem_union_right _
          (by rw [worldSymsCedent_add]; exact Finset.mem_union_left _
                (world_mem_worldSymsCedent hlf))
        rw [hS0] at hm; exact absurd hm (Finset.notMem_empty _)
      have hD2 : Δ₂ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun lf hlf => by
        have hm : lf.world ∈ S := Finset.mem_union_right _
          (by rw [worldSymsCedent_add]; exact Finset.mem_union_right _
                (world_mem_worldSymsCedent hlf))
        rw [hS0] at hm; exact absurd hm (Finset.notMem_empty _)
      have hstep2v : LabIKt2DNE R₀ (⟨v, A⟩ ::ₘ (Γ₂ + negCedent Δ₂)) ⟨v, .bot⟩ := by
        rw [← Multiset.cons_add]
        exact ih2 v fun z hz => h2.isPolytreeSeq.2 z hz v
          (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [worldSymsCedent_cons])))
      subst hR0; subst hG1; subst hG2; subst hD1; subst hD2
      simp only [negCedent_zero, add_zero] at hstep1 hstep2v ⊢
      have hcut := LabIKt2DNE.cut hstep1 hstep2v
      simpa using hcut.renameWorld (fun _ => x)
  | wkL hA _ _ ih =>
    intro x hx
    rw [Multiset.cons_add]
    exact .wkL hA (ih x fun z hz => hx z (by
      simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz ⊢; tauto))
  | wkR hA _ _ ih =>
    intro x hx
    rw [negCedent_cons, Multiset.add_cons]
    exact .wkL (Formula.isClosed_neg hA) (ih x fun z hz => hx z (by
      simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz ⊢; tauto))
  | cntrL _ _ ih =>
    intro x hx
    rw [Multiset.cons_add]
    exact .cntrL (by
      simpa [Multiset.cons_add] using ih x (by simpa [worldSymsCedent_cons] using hx))
  | cntrR _ _ ih =>
    intro x hx
    rw [negCedent_cons, Multiset.add_cons]
    exact .cntrL (by
      simpa [negCedent_cons, Multiset.add_cons] using
        ih x (by simpa [worldSymsCedent_cons] using hx))
  | @impL R₀ Γ₁ Γ₂ Δ₁ Δ₂ v A B _ h1 h2 ih1 ih2 =>
    intro x hx
    have d1 : LabIKt2DNE R₀ (Γ₁ + negCedent Δ₁) ⟨v, A⟩ := by
      have hp1 := ih1 v fun z hz => h1.isPolytreeSeq.2 z hz v
        (Finset.mem_union_right _ (by simp [worldSymsCedent_cons]))
      rw [negCedent_cons, Multiset.add_cons] at hp1
      exact .dne (h1.toLabKt2.isClosed_right ⟨v, A⟩ (Multiset.mem_cons_self _ _)) (.impR hp1)
    have d2 : LabIKt2DNE R₀ (⟨v, B⟩ ::ₘ (Γ₂ + negCedent Δ₂)) ⟨x, .bot⟩ := by
      rw [← Multiset.cons_add]
      exact ih2 x fun z hz => hx z (by
        simp only [Finset.mem_union, worldSymsCedent_cons, worldSymsCedent_add,
          Finset.mem_insert] at hz ⊢; tauto)
    have hjoin : (⟨v, .imp A B⟩ ::ₘ (Γ₁ + Γ₂)) + negCedent (Δ₁ + Δ₂) =
        ⟨v, .imp A B⟩ ::ₘ ((Γ₁ + negCedent Δ₁) + (Γ₂ + negCedent Δ₂)) := by
      rw [negCedent_add, Multiset.cons_add]; congr 1; ac_rfl
    rw [hjoin]
    exact .impL d1 d2
  | @impR R₀ Γ₀ Δ₀ v A B _ h1 ih =>
    intro x hx
    have hvx : Connected R₀ v x :=
      hx v (Finset.mem_union_right _ (by simp [worldSymsCedent_cons]))
    have hp := ih v fun z hz => by
      simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz
      rcases hz with (hR | (rfl | hG)) | (rfl | hD)
      · exact (hx z (Finset.mem_union_left _ (Finset.mem_union_left _ hR))).trans hvx.symm
      · exact Connected.refl _ _
      · exact (hx z (Finset.mem_union_left _ (Finset.mem_union_right _ hG))).trans hvx.symm
      · exact Connected.refl _ _
      · exact (hx z (Finset.mem_union_right _
          (by rw [worldSymsCedent_cons]; exact Finset.mem_insert_of_mem hD))).trans hvx.symm
    have hreorder : (⟨v, A⟩ ::ₘ Γ₀) + negCedent (⟨v, B⟩ ::ₘ Δ₀) =
        ⟨v, B.neg⟩ ::ₘ (⟨v, A⟩ ::ₘ (Γ₀ + negCedent Δ₀)) := by
      rw [negCedent_cons, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]
    rw [hreorder] at hp
    have hB : B.IsClosed := (isClosedCedent_cons.mp h1.toLabKt2.isClosed_right).1
    have dR : LabIKt2DNE R₀ (Γ₀ + negCedent Δ₀) ⟨v, .imp A B⟩ :=
      .impR (.dne hB (.impR hp))
    have hconc : Γ₀ + negCedent (⟨v, .imp A B⟩ ::ₘ Δ₀) =
        ⟨v, (Formula.imp A B).neg⟩ ::ₘ ((Γ₀ + negCedent Δ₀) + 0) := by
      rw [negCedent_cons, Multiset.add_cons, add_zero]
    rw [hconc]
    exact .impL dR (labIKt2DNE_simbotrule isClosedCedent_zero Formula.isClosed_bot hvx)
  | allL hA hC _ _ ih =>
    intro x hx
    rw [Multiset.cons_add]
    exact .allL hA hC (by
      simpa [Multiset.cons_add] using ih x (by
        intro z hz; exact hx z (by
          simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz ⊢; tauto)))
  | @allR R₀ Γ₀ Δ₀ v A P hA hPΓ hPΔ hPA _ _ ih =>
    intro x hx
    have hvx : Connected R₀ v x :=
      hx v (Finset.mem_union_right _ (by simp [worldSymsCedent_cons]))
    have hp := ih v fun z hz => by
      simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz
      rcases hz with (hR | hG) | (rfl | hD)
      · exact (hx z (Finset.mem_union_left _ (Finset.mem_union_left _ hR))).trans hvx.symm
      · exact (hx z (Finset.mem_union_left _ (Finset.mem_union_right _ hG))).trans hvx.symm
      · exact Connected.refl _ _
      · exact (hx z (Finset.mem_union_right _
          (by rw [worldSymsCedent_cons]; exact Finset.mem_insert_of_mem hD))).trans hvx.symm
    rw [negCedent_cons, Multiset.add_cons] at hp
    have hP_comb : P ∉ propSymsCedent (Γ₀ + negCedent Δ₀) := by
      rw [propSymsCedent_add, propSymsCedent_negCedent]
      simp [hPΓ, hPΔ]
    have dR : LabIKt2DNE R₀ (Γ₀ + negCedent Δ₀) ⟨v, A.all⟩ :=
      .allR hA hP_comb hPA (.dne (Formula.isClosed_subst0 hA trivial) (.impR hp))
    rw [negCedent_cons, Multiset.add_cons, ← add_zero (Γ₀ + negCedent Δ₀)]
    exact .impL dR (labIKt2DNE_simbotrule isClosedCedent_zero Formula.isClosed_bot hvx)
  | boxL hr _ _ ih =>
    intro x hx
    rw [Multiset.cons_add]
    exact .boxL hr (by
      simpa [Multiset.cons_add] using ih x fun z hz => hx z (by
        simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz ⊢
        rcases hz with (h1 | (rfl | h2)) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inl (dst_mem_worldSymsRel hr))
        · tauto
        · tauto))
  | @boxR R₀ Γ₀ Δ₀ v w A hwR hwΓ hwΔ hwv _ h1 ih =>
    intro x hx
    have hvx : Connected R₀ v x :=
      hx v (Finset.mem_union_right _ (by simp [worldSymsCedent_cons]))
    have hp := ih w fun z hz => by
      simp only [Finset.mem_union, worldSymsRel_insert, worldSymsCedent_cons,
        Finset.mem_insert, Finset.mem_singleton] at hz
      have hvw : Connected (insert ⟨v, w⟩ R₀) v w := .rel (Finset.mem_insert_self _ _)
      rcases hz with (((rfl | rfl) | hzR) | hzG) | (rfl | hzD)
      · exact hvw
      · exact Connected.refl _ _
      · exact ((hx z (Finset.mem_union_left _ (Finset.mem_union_left _ hzR))).trans
          hvx.symm).mono (Finset.subset_insert _ _) |>.trans hvw
      · exact ((hx z (Finset.mem_union_left _ (Finset.mem_union_right _ hzG))).trans
          hvx.symm).mono (Finset.subset_insert _ _) |>.trans hvw
      · exact Connected.refl _ _
      · exact ((hx z (Finset.mem_union_right _
          (by rw [worldSymsCedent_cons]; exact Finset.mem_insert_of_mem hzD))).trans
          hvx.symm).mono (Finset.subset_insert _ _) |>.trans hvw
    rw [negCedent_cons, Multiset.add_cons] at hp
    have hwC : w ∉ worldSymsCedent (Γ₀ + negCedent Δ₀) := by
      rw [worldSymsCedent_add, worldSymsCedent_negCedent]
      simp [hwΓ, hwΔ]
    have hAcl : A.IsClosed := (isClosedCedent_cons.mp h1.toLabKt2.isClosed_right).1
    have dR : LabIKt2DNE R₀ (Γ₀ + negCedent Δ₀) ⟨v, A.box⟩ :=
      .boxR hwR hwC hwv (.dne hAcl (.impR hp))
    rw [negCedent_cons, Multiset.add_cons, ← add_zero (Γ₀ + negCedent Δ₀)]
    exact .impL dR (labIKt2DNE_simbotrule isClosedCedent_zero Formula.isClosed_bot hvx)
  | bboxL hr _ _ ih =>
    intro x hx
    rw [Multiset.cons_add]
    exact .bboxL hr (by
      simpa [Multiset.cons_add] using ih x fun z hz => hx z (by
        simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz ⊢
        rcases hz with (h1 | (rfl | h2)) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inl (src_mem_worldSymsRel hr))
        · tauto
        · tauto))
  | @bboxR R₀ Γ₀ Δ₀ u v A huR huΓ huΔ huv _ h1 ih =>
    intro x hx
    have hvx : Connected R₀ v x :=
      hx v (Finset.mem_union_right _ (by simp [worldSymsCedent_cons]))
    have hp := ih u fun z hz => by
      simp only [Finset.mem_union, worldSymsRel_insert, worldSymsCedent_cons,
        Finset.mem_insert, Finset.mem_singleton] at hz
      have huv_c : Connected (insert ⟨u, v⟩ R₀) v u :=
        (Connected.rel (Finset.mem_insert_self _ _)).symm
      rcases hz with (((rfl | rfl) | hzR) | hzG) | (rfl | hzD)
      · exact Connected.refl _ _
      · exact huv_c
      · exact ((hx z (Finset.mem_union_left _ (Finset.mem_union_left _ hzR))).trans
          hvx.symm).mono (Finset.subset_insert _ _) |>.trans huv_c
      · exact ((hx z (Finset.mem_union_left _ (Finset.mem_union_right _ hzG))).trans
          hvx.symm).mono (Finset.subset_insert _ _) |>.trans huv_c
      · exact Connected.refl _ _
      · exact ((hx z (Finset.mem_union_right _
          (by rw [worldSymsCedent_cons]; exact Finset.mem_insert_of_mem hzD))).trans
          hvx.symm).mono (Finset.subset_insert _ _) |>.trans huv_c
    rw [negCedent_cons, Multiset.add_cons] at hp
    have huC : u ∉ worldSymsCedent (Γ₀ + negCedent Δ₀) := by
      rw [worldSymsCedent_add, worldSymsCedent_negCedent]
      simp [huΓ, huΔ]
    have hAcl : A.IsClosed := (isClosedCedent_cons.mp h1.toLabKt2.isClosed_right).1
    have dR : LabIKt2DNE R₀ (Γ₀ + negCedent Δ₀) ⟨v, A.bbox⟩ :=
      .bboxR huR huC huv (.dne hAcl (.impR hp))
    rw [negCedent_cons, Multiset.add_cons, ← add_zero (Γ₀ + negCedent Δ₀)]
    exact .impL dR (labIKt2DNE_simbotrule isClosedCedent_zero Formula.isClosed_bot hvx)

/-- Lemma `lem:lIKtSO+negneg` (`labelled-proofs-axiomat.tex` L1350): any polytree sequent derivable
in `LabKt2` translates to `LabIKt2DNE R (Γ + negCedent Δ) ⟨x, ⊥⟩` for every world symbol `x`
occurring in `R`, `Γ`, or `Δ`. -/
theorem labKt2_to_labIKt2DNE {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (hpoly : IsPolytreeSeq R Γ Δ) (h : LabKt2 cut R Γ Δ)
    {x : WorldSym} (hx : x ∈ worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ) :
    LabIKt2DNE R (Γ + negCedent Δ) ⟨x, .bot⟩ :=
  treeLabKt2_to_labIKt2DNE_aux (labKt2_tree_like hpoly h) x fun z hz => hpoly.2 z hz x hx

/-! ### Classical Duality `¬ lfm u R (¬Δ) ↔ rfm u R Δ` and Classical Soundness -/

private theorem kt2_iff_refl {A : Formula} (hA : A.IsClosed) : Kt2Provable (A.iff A) :=
  .ofIKt2 (ikt2_iff_refl hA)

private theorem isClosed_iff_components {X Y : Formula} (hxy : (X.iff Y).IsClosed) :
    X.IsClosed ∧ Y.IsClosed := by
  have h1 : (Formula.subst0 ((X.imp Y).shift 1 0) Formula.bot).IsClosed :=
    Formula.closedAt_subst0 hxy.1.1 Formula.isClosed_bot
  rwa [Formula.subst0_shift1] at h1

private theorem kt2_iff_mp {A B : Formula} (h : Kt2Provable (A.iff B)) :
    Kt2Provable (A.imp B) := by
  have ⟨hA, hB⟩ := isClosed_iff_components (kt2_isClosed h)
  exact .mp (.ofIKt2 (ikt2_and_elim_l (Formula.isClosed_imp hA hB) (Formula.isClosed_imp hB hA))) h

private theorem kt2_iff_mpr {A B : Formula} (h : Kt2Provable (A.iff B)) :
    Kt2Provable (B.imp A) := by
  have ⟨hA, hB⟩ := isClosed_iff_components (kt2_isClosed h)
  exact .mp (.ofIKt2 (ikt2_and_elim_r (Formula.isClosed_imp hA hB) (Formula.isClosed_imp hB hA))) h

private theorem kt2_iff_intro {A B : Formula}
    (h1 : Kt2Provable (A.imp B)) (h2 : Kt2Provable (B.imp A)) : Kt2Provable (A.iff B) :=
  .mp (.mp (.ofIKt2 (ikt2_and_intro (kt2_isClosed h1) (kt2_isClosed h2))) h1) h2

private theorem kt2_iff_symm {A B : Formula} (h : Kt2Provable (A.iff B)) :
    Kt2Provable (B.iff A) :=
  kt2_iff_intro (kt2_iff_mpr h) (kt2_iff_mp h)

private theorem kt2_iff_trans {A B C : Formula}
    (h1 : Kt2Provable (A.iff B)) (h2 : Kt2Provable (B.iff C)) : Kt2Provable (A.iff C) := by
  have ⟨hA, hB⟩ := kt2_isClosed (kt2_iff_mp h1)
  have hC := (kt2_isClosed (kt2_iff_mp h2)).2
  exact kt2_iff_intro
    (.mp (.mp (.ofIKt2 (ikt2_imp_comp hA hB hC)) (kt2_iff_mp h1)) (kt2_iff_mp h2))
    (.mp (.mp (.ofIKt2 (ikt2_imp_comp hC hB hA)) (kt2_iff_mpr h2)) (kt2_iff_mpr h1))

private theorem kt2_imp_congr {A A' B B' : Formula}
    (h1 : Kt2Provable (A'.imp A)) (h2 : Kt2Provable (B.imp B')) :
    Kt2Provable ((A.imp B).imp (A'.imp B')) := by
  have ⟨hA', hA⟩ := kt2_isClosed h1
  have ⟨hB, hB'⟩ := kt2_isClosed h2
  have h1' : Kt2Provable ((A.imp B).imp (A'.imp B)) :=
    Kt2Provable.mp (.ofIKt2 (ikt2_imp_comp hA' hA hB)) h1
  have h2' : Kt2Provable ((A'.imp B).imp (A'.imp B')) :=
    Kt2Provable.mp (.ofIKt2 (.axS hA' hB hB'))
      (.mp (.ofIKt2 (.axK (Formula.isClosed_imp hB hB') hA')) h2)
  exact .mp (.mp (.ofIKt2 (ikt2_imp_comp (Formula.isClosed_imp hA hB)
    (Formula.isClosed_imp hA' hB) (Formula.isClosed_imp hA' hB'))) h1') h2'

private theorem kt2_iff_imp_congr {A A' B B' : Formula}
    (h1 : Kt2Provable (A.iff A')) (h2 : Kt2Provable (B.iff B')) :
    Kt2Provable ((A.imp B).iff (A'.imp B')) :=
  kt2_iff_intro (kt2_imp_congr (kt2_iff_mpr h1) (kt2_iff_mp h2))
    (kt2_imp_congr (kt2_iff_mp h1) (kt2_iff_mpr h2))

private theorem kt2_iff_neg_congr {A B : Formula} (h : Kt2Provable (A.iff B)) :
    Kt2Provable (A.neg.iff B.neg) :=
  kt2_iff_imp_congr h (kt2_iff_refl Formula.isClosed_bot)

private theorem kt2_iff_or_congr {A A' B B' : Formula}
    (h1 : Kt2Provable (A.iff A')) (h2 : Kt2Provable (B.iff B')) :
    Kt2Provable ((A.or B).iff (A'.or B')) := by
  have ⟨hA, hA'⟩ := kt2_isClosed (kt2_iff_mp h1)
  have ⟨hB, hB'⟩ := kt2_isClosed (kt2_iff_mp h2)
  have hL : Kt2Provable ((A.or B).imp (A'.or B')) :=
    .mp (.mp (.ofIKt2 (ikt2_or_elim hA hB (Formula.isClosed_or hA' hB')))
      (.mp (.mp (.ofIKt2 (ikt2_imp_comp hA hA' (Formula.isClosed_or hA' hB'))) (kt2_iff_mp h1))
        (.ofIKt2 (ikt2_or_intro_l hA' hB'))))
      (.mp (.mp (.ofIKt2 (ikt2_imp_comp hB hB' (Formula.isClosed_or hA' hB'))) (kt2_iff_mp h2))
        (.ofIKt2 (ikt2_or_intro_r hA' hB')))
  have hR : Kt2Provable ((A'.or B').imp (A.or B)) :=
    .mp (.mp (.ofIKt2 (ikt2_or_elim hA' hB' (Formula.isClosed_or hA hB)))
      (.mp (.mp (.ofIKt2 (ikt2_imp_comp hA' hA (Formula.isClosed_or hA hB))) (kt2_iff_mpr h1))
        (.ofIKt2 (ikt2_or_intro_l hA hB))))
      (.mp (.mp (.ofIKt2 (ikt2_imp_comp hB' hB (Formula.isClosed_or hA hB))) (kt2_iff_mpr h2))
        (.ofIKt2 (ikt2_or_intro_r hA hB)))
  exact kt2_iff_intro hL hR

private theorem kt2_iff_box_congr {A B : Formula} (h : Kt2Provable (A.iff B)) :
    Kt2Provable (A.box.iff B.box) := by
  have ⟨hA, hB⟩ := kt2_isClosed (kt2_iff_mp h)
  exact kt2_iff_intro (.mp (.ofIKt2 (.axDBox hA hB)) (.necBox (kt2_iff_mp h)))
    (.mp (.ofIKt2 (.axDBox hB hA)) (.necBox (kt2_iff_mpr h)))

private theorem kt2_iff_bbox_congr {A B : Formula} (h : Kt2Provable (A.iff B)) :
    Kt2Provable (A.bbox.iff B.bbox) := by
  have ⟨hA, hB⟩ := kt2_isClosed (kt2_iff_mp h)
  exact kt2_iff_intro (.mp (.ofIKt2 (.axDBBox hA hB)) (.necBBox (kt2_iff_mp h)))
    (.mp (.ofIKt2 (.axDBBox hB hA)) (.necBBox (kt2_iff_mpr h)))

private theorem kt2_iff_dia_congr {A B : Formula} (h : Kt2Provable (A.iff B)) :
    Kt2Provable (A.dia.iff B.dia) := by
  have ⟨hA, hB⟩ := kt2_isClosed (kt2_iff_mp h)
  exact kt2_iff_intro (.mp (.ofIKt2 (.axDDia hA hB)) (.necBox (kt2_iff_mp h)))
    (.mp (.ofIKt2 (.axDDia hB hA)) (.necBox (kt2_iff_mpr h)))

private theorem kt2_iff_bdia_congr {A B : Formula} (h : Kt2Provable (A.iff B)) :
    Kt2Provable (A.bdia.iff B.bdia) := by
  have ⟨hA, hB⟩ := kt2_isClosed (kt2_iff_mp h)
  exact kt2_iff_intro (.mp (.ofIKt2 (.axDBDia hA hB)) (.necBBox (kt2_iff_mp h)))
    (.mp (.ofIKt2 (.axDBDia hB hA)) (.necBBox (kt2_iff_mpr h)))

private theorem ikt2_bigAnd_set_iff {L₁ L₂ : List Formula}
    (h1 : ∀ A ∈ L₁, A.IsClosed) (h2 : ∀ A ∈ L₂, A.IsClosed)
    (heq : ∀ A, A ∈ L₁ ↔ A ∈ L₂) :
    IKt2Provable ((bigAnd L₁).iff (bigAnd L₂)) :=
  ikt2_iff_intro
    (ikt2_imp_bigAnd (isClosed_bigAnd h1) h2 fun A hA => ikt2_bigAnd_mem h1 ((heq A).mpr hA))
    (ikt2_imp_bigAnd (isClosed_bigAnd h2) h1 fun A hA => ikt2_bigAnd_mem h2 ((heq A).mp hA))

private theorem ikt2_bigAnd_append (L₁ L₂ : List Formula)
    (h1 : ∀ A ∈ L₁, A.IsClosed) (h2 : ∀ A ∈ L₂, A.IsClosed) :
    IKt2Provable ((bigAnd (L₁ ++ L₂)).iff ((bigAnd L₁).and (bigAnd L₂))) := by
  induction L₁ with
  | nil =>
    rw [List.nil_append, bigAnd_nil]
    exact ikt2_iff_symm (ikt2_and_top_l (isClosed_bigAnd h2))
  | cons A L₁ ih =>
    have hA := h1 A List.mem_cons_self
    have h1' : ∀ B ∈ L₁, B.IsClosed := fun B hB => h1 B (List.mem_cons_of_mem _ hB)
    rw [List.cons_append, bigAnd_cons, bigAnd_cons]
    exact ikt2_iff_trans (ikt2_iff_and_congr (ikt2_iff_refl hA) (ih h1'))
      (ikt2_iff_symm (ikt2_and_assoc hA (isClosed_bigAnd h1') (isClosed_bigAnd h2)))

private theorem kt2_neg_bigAnd_map_iff_bigOr_gen {α : Type*} (L : List α) (f g : α → Formula)
    (hfg : ∀ x ∈ L, (f x).IsClosed ∧ (g x).IsClosed ∧ Kt2Provable ((f x).neg.iff (g x))) :
    Kt2Provable ((bigAnd (L.map f)).neg.iff (bigOr (L.map g))) := by
  induction L with
  | nil => simpa only [List.map_nil, bigAnd_nil, bigOr_nil] using kt2_neg_top_iff_bot
  | cons x L ih =>
    have hx := hfg x List.mem_cons_self
    have hLcl : (bigAnd (L.map f)).IsClosed := isClosed_bigAnd fun _ h => by
      rcases List.mem_map.mp h with ⟨y, hy, rfl⟩
      exact (hfg y (List.mem_cons_of_mem _ hy)).1
    rw [List.map_cons, List.map_cons, bigAnd_cons, bigOr_cons]
    exact kt2_iff_trans (kt2_neg_and_iff_or_neg hx.1 hLcl)
      (kt2_iff_or_congr hx.2.2 (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy)))

/-- Classical duality (`labelled-proofs-axiomat.tex` L1487):
`Kt2 ⊢ ¬ lfm u R (negCedent Δ) ↔ rfm u R Δ` for every closed cedent `Δ`. -/
theorem kt2_neg_lfm_negCedent_iff_rfm (u : WorldSym) (R : RelCtx) {Δ : Cedent}
    (hΔ : IsClosedCedent Δ) :
    Kt2Provable ((lfm u R (negCedent Δ)).neg.iff (rfm u R Δ)) := by
  have aux : ∀ n S u, S.card = n →
      Kt2Provable ((lfm u S (negCedent Δ)).neg.iff (rfm u S Δ)) := fun n =>
    Nat.strongRecOn n fun n ih S u hcard => by
      have hΔn : IsClosedCedent (negCedent Δ) := isClosedCedent_negCedent.mpr hΔ
      have hloc_set : ∀ A, A ∈ localFormulas u (negCedent Δ) ↔
          A ∈ (localFormulas u Δ).map Formula.neg := fun A => by
        simp only [mem_localFormulas, mem_negCedent, List.mem_map]
        constructor
        · rintro ⟨⟨w, B⟩, hB, heq⟩
          have hw : u = w := congrArg LabFormula.world heq
          subst hw
          exact ⟨B, hB, (congrArg LabFormula.formula heq).symm⟩
        · rintro ⟨B, hB, rfl⟩
          exact ⟨⟨u, B⟩, hB, rfl⟩
      have hlocN_cl : ∀ A ∈ localFormulas u (negCedent Δ), A.IsClosed :=
        fun _ h => hΔn _ (mem_localFormulas.mp h)
      have hlocM_cl : ∀ A ∈ (localFormulas u Δ).map Formula.neg, A.IsClosed := by
        intro A hA; rcases List.mem_map.mp hA with ⟨B, hB, rfl⟩
        exact Formula.isClosed_neg (hΔ _ (mem_localFormulas.mp hB))
      have hloc_iff : Kt2Provable ((bigAnd (localFormulas u (negCedent Δ))).neg.iff
          (bigOr (localFormulas u Δ))) := by
        have h1 : Kt2Provable ((bigAnd (localFormulas u (negCedent Δ))).neg.iff
            (bigAnd ((localFormulas u Δ).map Formula.neg)).neg) :=
          kt2_iff_neg_congr (.ofIKt2 (ikt2_bigAnd_set_iff hlocN_cl hlocM_cl hloc_set))
        have h2 := kt2_neg_bigAnd_map_iff_bigOr_gen (localFormulas u Δ) Formula.neg _root_.id
          fun B hB =>
            have hBcl := hΔ _ (mem_localFormulas.mp hB)
            ⟨Formula.isClosed_neg hBcl, hBcl, kt2_neg_neg_iff hBcl⟩
        have hmap_id : (localFormulas u Δ).map _root_.id = localFormulas u Δ := List.map_id' _
        rw [hmap_id] at h2
        exact kt2_iff_trans h1 h2
      have hfwd_iff : Kt2Provable
          ((bigAnd ((fwdNeighbors u S).map fun v =>
            (lfm v (relComponent S v u) (negCedent Δ)).dia)).neg.iff
          (bigOr ((fwdNeighbors u S).map fun v => (rfm v (relComponent S v u) Δ).box))) := by
        refine kt2_neg_bigAnd_map_iff_bigOr_gen (fwdNeighbors u S) _ _ fun v hv => ?_
        have hLcl : (lfm v (relComponent S v u) (negCedent Δ)).IsClosed := isClosed_lfm _ _ hΔn
        have hRcl : (rfm v (relComponent S v u) Δ).IsClosed := isClosed_rfm _ _ hΔ
        have hih := ih _ (hcard ▸ card_relComponent_lt (Or.inl (mem_fwdNeighbors.mp hv))) _ v rfl
        have hdne : Kt2Provable ((lfm v (relComponent S v u) (negCedent Δ)).dia.neg.iff
            (lfm v (relComponent S v u) (negCedent Δ)).neg.box) :=
          kt2_iff_trans
            (kt2_iff_neg_congr (kt2_iff_dia_congr (kt2_iff_symm (kt2_neg_neg_iff hLcl))))
            (kt2_neg_dia_neg_iff_box (Formula.isClosed_neg hLcl))
        exact ⟨Formula.isClosed_dia hLcl, Formula.isClosed_box hRcl,
          kt2_iff_trans hdne (kt2_iff_box_congr hih)⟩
      have hbwd_iff : Kt2Provable
          ((bigAnd ((bwdNeighbors u S).map fun v =>
            (lfm v (relComponent S v u) (negCedent Δ)).bdia)).neg.iff
          (bigOr ((bwdNeighbors u S).map fun v => (rfm v (relComponent S v u) Δ).bbox))) := by
        refine kt2_neg_bigAnd_map_iff_bigOr_gen (bwdNeighbors u S) _ _ fun v hv => ?_
        have hLcl : (lfm v (relComponent S v u) (negCedent Δ)).IsClosed := isClosed_lfm _ _ hΔn
        have hRcl : (rfm v (relComponent S v u) Δ).IsClosed := isClosed_rfm _ _ hΔ
        have hih := ih _ (hcard ▸ card_relComponent_lt (Or.inr (mem_bwdNeighbors.mp hv))) _ v rfl
        have hdne : Kt2Provable ((lfm v (relComponent S v u) (negCedent Δ)).bdia.neg.iff
            (lfm v (relComponent S v u) (negCedent Δ)).neg.bbox) :=
          kt2_iff_trans
            (kt2_iff_neg_congr (kt2_iff_bdia_congr (kt2_iff_symm (kt2_neg_neg_iff hLcl))))
            (kt2_neg_bdia_neg_iff_bbox (Formula.isClosed_neg hLcl))
        exact ⟨Formula.isClosed_bdia hLcl, Formula.isClosed_bbox hRcl,
          kt2_iff_trans hdne (kt2_iff_bbox_congr hih)⟩
      have hFc : (bigAnd ((fwdNeighbors u S).map fun v =>
          (lfm v (relComponent S v u) (negCedent Δ)).dia)).IsClosed :=
        isClosed_bigAnd fun _ h => by
          rcases List.mem_map.mp h with ⟨_, _, rfl⟩
          exact Formula.isClosed_dia (isClosed_lfm _ _ hΔn)
      have hBc : (bigAnd ((bwdNeighbors u S).map fun v =>
          (lfm v (relComponent S v u) (negCedent Δ)).bdia)).IsClosed :=
        isClosed_bigAnd fun _ h => by
          rcases List.mem_map.mp h with ⟨_, _, rfl⟩
          exact Formula.isClosed_bdia (isClosed_lfm _ _ hΔn)
      have hLc : (bigAnd (localFormulas u (negCedent Δ))).IsClosed := isClosed_bigAnd hlocN_cl
      rw [lfm_eq, rfm_eq]
      exact kt2_iff_trans (kt2_neg_and_iff_or_neg hLc (Formula.isClosed_and hFc hBc))
        (kt2_iff_or_congr hloc_iff (kt2_iff_trans (kt2_neg_and_iff_or_neg hFc hBc)
          (kt2_iff_or_congr hfwd_iff hbwd_iff)))
  exact aux R.card R u rfl

/-! ### Counterexample to Literal Lemma 7.32, Sharp Repairs, and `prop:axiomsoundness` Item 2 -/

private theorem ikt2_lfm_empty_fresh {w : WorldSym} {Γ : Cedent} (hwΓ : w ∉ worldSymsCedent Γ) :
    IKt2Provable ((lfm w ∅ Γ).iff Formula.top) := by
  have hloc : localFormulas w Γ = [] := by
    cases h : localFormulas w Γ with
    | nil => rfl
    | cons A rest =>
      have hm : A ∈ localFormulas w Γ := h ▸ List.mem_cons_self
      exact absurd (world_mem_worldSymsCedent (mem_localFormulas.mp hm)) hwΓ
  have hfwd : fwdNeighbors w ∅ = [] := by
    cases h : fwdNeighbors w ∅ with
    | nil => rfl
    | cons x rest =>
      have hm : x ∈ fwdNeighbors w ∅ := h ▸ List.mem_cons_self
      exact absurd (mem_fwdNeighbors.mp hm) (Finset.notMem_empty _)
  have hbwd : bwdNeighbors w ∅ = [] := by
    cases h : bwdNeighbors w ∅ with
    | nil => rfl
    | cons x rest =>
      have hm : x ∈ bwdNeighbors w ∅ := h ▸ List.mem_cons_self
      exact absurd (mem_bwdNeighbors.mp hm) (Finset.notMem_empty _)
  rw [lfm_eq, hloc, hfwd, hbwd]
  simp only [List.map_nil, bigAnd_nil]
  have hT := Formula.isClosed_top
  exact ikt2_iff_trans (ikt2_and_top_l (Formula.isClosed_and hT hT)) (ikt2_and_top_l hT)

private def counterCfmRelModel : RelModel.{0} where
  World := Fin 3
  rel v w := v = 0 ∧ (w = 1 ∨ w = 2)
  predDom := Set.univ
  interp P w := P = 0 ∧ w = 1
  interp_mem _ := trivial

private theorem counterCfmRelModel_isComprehensive : counterCfmRelModel.IsComprehensive :=
  fun _ _ _ => trivial

/-- Counterexample refuting the literal statement of `lem:sequent-soundness-classical`
(`labelled-proofs-axiomat.tex:1337-1341`): on the polytree sequent
`{⟨0, 1⟩} | {⟨1, P₀⟩} ⇒ {⟨1, P₀⟩}`, which is cut-free provable in `LabKt2`, `cfm 0 ...` reduces
to `◇P₀ → □P₀` and fails on a 3-world branching relational model. -/
theorem not_kt2_cfm_literal :
    IsPolytreeSeq {⟨0, 1⟩} {⟨1, Formula.prop 0⟩} {⟨1, Formula.prop 0⟩} ∧
    LabKt2 false {⟨0, 1⟩} {⟨1, Formula.prop 0⟩} {⟨1, Formula.prop 0⟩} ∧
    (0 ∈ worldSymsRel {⟨0, 1⟩}) ∧
    ¬ Kt2Provable (cfm 0 {⟨0, 1⟩} {⟨1, Formula.prop 0⟩} {⟨1, Formula.prop 0⟩}) := by
  have hpoly : IsPolytreeSeq {⟨0, 1⟩} {⟨1, Formula.prop 0⟩} {⟨1, Formula.prop 0⟩} := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a ha; simp only [Finset.mem_singleton] at ha; subst ha; decide
    · intro a ha hr
      simp only [Finset.mem_singleton] at ha hr; subst ha
      exact absurd (congrArg RelAtom.src hr) (by decide)
    · intro a ha hc
      simp only [Finset.mem_singleton] at ha; subst ha
      rw [Finset.erase_singleton] at hc
      rw [connected_not_mem_iff (by simp)] at hc
      exact absurd hc (by decide)
    · intro u hu v hv
      simp only [worldSymsRel_singleton, Finset.mem_insert, Finset.mem_singleton] at hu hv
      have h01 : Connected ({⟨0, 1⟩} : RelCtx) 0 1 := .rel (Finset.mem_singleton_self _)
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Connected.refl _ _
      · exact h01
      · exact h01.symm
      · exact Connected.refl _ _
    · intro u hu v hv
      simp only [Finset.mem_union, worldSymsRel_singleton, worldSymsCedent_singleton,
        Finset.mem_insert, Finset.mem_singleton] at hu hv
      have h01 : Connected ({⟨0, 1⟩} : RelCtx) 0 1 := .rel (Finset.mem_singleton_self _)
      rcases hu with ((rfl | rfl) | rfl) | rfl <;>
        rcases hv with ((rfl | rfl) | rfl) | rfl <;>
        first | exact Connected.refl _ _ | exact h01 | exact h01.symm
  refine ⟨hpoly, .id trivial, by simp [worldSymsRel_singleton], ?_⟩
  intro hprov
  have hval := kt2_sound_rel hprov counterCfmRelModel counterCfmRelModel_isComprehensive (0 : Fin 3)
  have h01 : ⟨0, 1⟩ ∈ ({⟨0, 1⟩} : RelCtx) := Finset.mem_singleton_self _
  have hGamma : IsClosedCedent {⟨1, Formula.prop 0⟩} := isClosedCedent_singleton.mpr trivial
  have hL : IKt2Provable ((lfm 0 {⟨0, 1⟩} {⟨1, Formula.prop 0⟩}).iff
      ((lfm 0 (relComponent {⟨0, 1⟩} 0 1) {⟨1, Formula.prop 0⟩}).and
        (lfm 1 (relComponent {⟨0, 1⟩} 1 0) {⟨1, Formula.prop 0⟩}).dia)) :=
    lfm_split_fwd hpoly.1 hGamma h01
  have hdia : counterCfmRelModel.sat (fun _ => counterCfmRelModel.interp 0) (0 : Fin 3)
      ((Formula.prop 0).dia) :=
    RelModel.sat_dia_of_exists (R := counterCfmRelModel) (w := (1 : Fin 3)) ⟨rfl, Or.inl rfl⟩
      ⟨rfl, rfl⟩
  have hL_sat : counterCfmRelModel.sat (fun _ => counterCfmRelModel.interp 0) (0 : Fin 3)
      (lfm 0 {⟨0, 1⟩} {⟨1, Formula.prop 0⟩}) := by
    have hsat_split := kt2_sound_rel (.ofIKt2 (ikt2_iff_mpr hL)) counterCfmRelModel
      counterCfmRelModel_isComprehensive (0 : Fin 3)
    apply hsat_split
    have hl0 : IKt2Provable (lfm 0 (relComponent {⟨0, 1⟩} 0 1) {⟨1, Formula.prop 0⟩}) := by
      have hn : (relComponent {⟨0, 1⟩} 0 1) = ∅ := by
        ext a
        simp only [mem_relComponent, mem_relWithout, Finset.mem_singleton, Finset.notMem_empty]
        tauto
      rw [hn]
      have hT := ikt2_lfm_empty_fresh (w := 0) (Γ := {⟨1, Formula.prop 0⟩})
        (by simp [worldSymsCedent_singleton])
      exact .mp (ikt2_iff_mpr hT) ikt2_top
    have hdia_lfm : counterCfmRelModel.sat (fun _ => counterCfmRelModel.interp 0) (0 : Fin 3)
        (lfm 1 (relComponent {⟨0, 1⟩} 1 0) {⟨1, Formula.prop 0⟩}).dia := by
      have hn : (relComponent {⟨0, 1⟩} 1 0) = ∅ := by
        ext a
        simp only [mem_relComponent, mem_relWithout, Finset.mem_singleton, Finset.notMem_empty]
        tauto
      rw [hn]
      have hl1 : IKt2Provable ((Formula.prop 0).imp (lfm 1 ∅ {⟨1, Formula.prop 0⟩})) := by
        have h1 := lfm_cons_here (u := 1) (R := ∅) (Γ := (0 : Cedent)) (B := Formula.prop 0)
          ⟨by simp, by simp, by simp, by simp [worldSymsRel_empty]⟩ isClosedCedent_zero trivial
        have hT := ikt2_lfm_empty_fresh (w := 1) (Γ := (0 : Cedent))
          (by simp [worldSymsCedent_zero])
        exact ikt2_iff_mpr (ikt2_iff_trans h1 (ikt2_iff_trans
          (ikt2_iff_and_congr hT (ikt2_iff_refl trivial)) (ikt2_and_top_l trivial)))
      exact kt2_sound_rel (.ofIKt2 (ikt2_dia_map hl1)) counterCfmRelModel
        counterCfmRelModel_isComprehensive (0 : Fin 3) hdia
    have hpair := kt2_sound_rel (.ofIKt2 (ikt2_and_intro
      (isClosed_lfm 0 (relComponent {⟨0, 1⟩} 0 1) hGamma)
      (Formula.isClosed_dia (isClosed_lfm 1 (relComponent {⟨0, 1⟩} 1 0) hGamma))))
      counterCfmRelModel counterCfmRelModel_isComprehensive (0 : Fin 3)
    exact hpair (kt2_sound_rel (.ofIKt2 hl0) counterCfmRelModel
      counterCfmRelModel_isComprehensive (0 : Fin 3)) hdia_lfm
  have hR_sat : counterCfmRelModel.sat (fun _ => counterCfmRelModel.interp 0) (0 : Fin 3)
      (rfm 0 {⟨0, 1⟩} {⟨1, Formula.prop 0⟩}) := by
    rw [cfm_eq] at hval
    exact hval hL_sat
  have hneg := kt2_sound_rel (kt2_iff_mpr (kt2_neg_lfm_negCedent_iff_rfm 0 {⟨0, 1⟩} hGamma))
    counterCfmRelModel counterCfmRelModel_isComprehensive (0 : Fin 3) hR_sat
  have hneg_imp : counterCfmRelModel.sat (fun _ => counterCfmRelModel.interp 0) (0 : Fin 3)
      (lfm 0 {⟨0, 1⟩} (negCedent {⟨1, Formula.prop 0⟩})) := by
    have hn0 : (relComponent {⟨0, 1⟩} 0 1) = ∅ := by
      ext a
      simp only [mem_relComponent, mem_relWithout, Finset.mem_singleton, Finset.notMem_empty]
      tauto
    have hn1 : (relComponent {⟨0, 1⟩} 1 0) = ∅ := by
      ext a
      simp only [mem_relComponent, mem_relWithout, Finset.mem_singleton, Finset.notMem_empty]
      tauto
    have hL' := lfm_split_fwd hpoly.1 (isClosedCedent_negCedent.mpr hGamma) h01
    rw [hn0, hn1] at hL'
    have hnc : negCedent {⟨1, Formula.prop 0⟩} = {⟨1, (Formula.prop 0).neg⟩} :=
      negCedent_singleton _
    have h0_top : IKt2Provable (lfm 0 ∅ (negCedent {⟨1, Formula.prop 0⟩})) := by
      rw [hnc]
      have hT := ikt2_lfm_empty_fresh (w := 0) (Γ := {⟨1, (Formula.prop 0).neg⟩})
        (by simp [worldSymsCedent_singleton])
      exact .mp (ikt2_iff_mpr hT) ikt2_top
    have h1_neg : IKt2Provable ((Formula.prop 0).neg.imp
        (lfm 1 ∅ (negCedent {⟨1, Formula.prop 0⟩}))) := by
      rw [hnc]
      have h1 := lfm_cons_here (u := 1) (R := ∅) (Γ := 0) (B := (Formula.prop 0).neg)
        ⟨by simp, by simp, by simp, by simp [worldSymsRel_empty]⟩ isClosedCedent_zero
        (Formula.isClosed_neg trivial)
      have hT := ikt2_lfm_empty_fresh (w := 1) (Γ := 0) (by simp [worldSymsCedent_zero])
      exact ikt2_iff_mpr (ikt2_iff_trans h1
        (ikt2_iff_trans (ikt2_iff_and_congr hT (ikt2_iff_refl (Formula.isClosed_neg trivial)))
          (ikt2_and_top_l (Formula.isClosed_neg trivial))))
    have hdia2 : counterCfmRelModel.sat (fun _ => counterCfmRelModel.interp 0) (0 : Fin 3)
        (lfm 1 ∅ (negCedent {⟨1, Formula.prop 0⟩})).dia :=
      kt2_sound_rel (.ofIKt2 (ikt2_dia_map h1_neg)) counterCfmRelModel
        counterCfmRelModel_isComprehensive (0 : Fin 3)
        (RelModel.sat_dia_of_exists (R := counterCfmRelModel) (w := (2 : Fin 3))
          ⟨rfl, Or.inr rfl⟩ fun h => by cases h.2)
    have hpair := kt2_sound_rel (.ofIKt2 (ikt2_and_intro
      (isClosed_lfm 0 ∅ (isClosedCedent_negCedent.mpr hGamma))
      (Formula.isClosed_dia (isClosed_lfm 1 ∅ (isClosedCedent_negCedent.mpr hGamma)))))
      counterCfmRelModel counterCfmRelModel_isComprehensive (0 : Fin 3)
    exact kt2_sound_rel (.ofIKt2 (ikt2_iff_mpr hL')) counterCfmRelModel
      counterCfmRelModel_isComprehensive (0 : Fin 3) (hpair (kt2_sound_rel (.ofIKt2 h0_top)
        counterCfmRelModel counterCfmRelModel_isComprehensive (0 : Fin 3)) hdia2)
  have hbot := hneg hneg_imp
  exact (RelModel.sat_bvar counterCfmRelModel _ (0 : Fin 3) 0).mp (hbot (fun _ => False) trivial)

/-- Sharp repair (general form) of `lem:sequent-soundness-classical`: every polytree sequent
provable in `LabKt2` has `Kt2 ⊢ ¬ lfm u R (Γ + negCedent Δ)` for every world symbol `u` occurring
in `R`, `Γ`, or `Δ`. -/
theorem labKt2_neg_lfm_sound {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (hpoly : IsPolytreeSeq R Γ Δ) (h : LabKt2 cut R Γ Δ)
    {u : WorldSym} (hu : u ∈ worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ) :
    Kt2Provable ((lfm u R (Γ + negCedent Δ)).neg) := by
  have hdne := labKt2_to_labIKt2DNE hpoly h hu
  have hpoly' : IsPolytreeSeq R (Γ + negCedent Δ) {⟨u, .bot⟩} := by
    refine ⟨hpoly.1, fun x hx y hy => ?_⟩
    have hsub : worldSymsRel R ∪ worldSymsCedent (Γ + negCedent Δ) ∪ worldSymsCedent {⟨u, .bot⟩} ⊆
        worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ := by
      intro z hz
      simp only [Finset.mem_union, worldSymsCedent_add, worldSymsCedent_negCedent,
        worldSymsCedent_singleton, Finset.mem_singleton] at hz ⊢
      rcases hz with ((hR | (hG | hD)) | rfl)
      · exact Or.inl (Or.inl hR)
      · exact Or.inl (Or.inr hG)
      · exact Or.inr hD
      · simp only [Finset.mem_union] at hu; tauto
    exact hpoly.2 x (hsub hx) y (hsub hy)
  have hifm := labIKt2DNE_ifm_sound hpoly' hdne (u := u) (Or.inr rfl)
  rwa [ifm_self] at hifm

/-- Sharp repair (empty-LHS specialization) of `lem:sequent-soundness-classical`: for any polytree
sequent with empty LHS derivable in `LabKt2`, `Kt2 ⊢ cfm u R 0 Δ`. -/
theorem labKt2_cfm_sound_empty_lhs {cut : Bool} {R : RelCtx} {Δ : Cedent}
    (hpoly : IsPolytreeSeq R 0 Δ) (h : LabKt2 cut R 0 Δ)
    {u : WorldSym} (hu : u ∈ worldSymsRel R ∪ worldSymsCedent 0 ∪ worldSymsCedent Δ) :
    Kt2Provable (cfm u R 0 Δ) := by
  have hneg := labKt2_neg_lfm_sound hpoly h hu
  rw [zero_add] at hneg
  have hrfm : Kt2Provable (rfm u R Δ) :=
    .mp (kt2_iff_mp (kt2_neg_lfm_negCedent_iff_rfm u R h.isClosed_right)) hneg
  rw [cfm_eq]
  exact .mp (.ofIKt2 (.axK (isClosed_rfm u R h.isClosed_right)
    (isClosed_lfm u R isClosedCedent_zero))) hrfm

/-- Sharp repair (empty-relation specialization) of `lem:sequent-soundness-classical`: for any
polytree sequent over `R = ∅` derivable in `LabKt2`, `Kt2 ⊢ cfm u ∅ Γ Δ`. -/
theorem labKt2_cfm_sound_empty_rel {cut : Bool} {Γ Δ : Cedent}
    (hpoly : IsPolytreeSeq ∅ Γ Δ) (h : LabKt2 cut ∅ Γ Δ)
    {u : WorldSym} (hu : u ∈ worldSymsRel ∅ ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ) :
    Kt2Provable (cfm u ∅ Γ Δ) := by
  have hneg := labKt2_neg_lfm_sound hpoly h hu
  have hΓ := h.isClosed_left
  have hΔ := isClosedCedent_negCedent.mpr h.isClosed_right
  have hfwd_nil : fwdNeighbors u ∅ = [] := by
    cases hf : fwdNeighbors u ∅ with
    | nil => rfl
    | cons v _ =>
      exact absurd (mem_fwdNeighbors.mp (hf ▸ List.mem_cons_self)) (Finset.notMem_empty _)
  have hbwd_nil : bwdNeighbors u ∅ = [] := by
    cases hb : bwdNeighbors u ∅ with
    | nil => rfl
    | cons v _ =>
      exact absurd (mem_bwdNeighbors.mp (hb ▸ List.mem_cons_self)) (Finset.notMem_empty _)
  have hlfm_loc : ∀ {Θ : Cedent}, IsClosedCedent Θ →
      IKt2Provable ((lfm u ∅ Θ).iff (bigAnd (localFormulas u Θ))) := fun {Θ} hΘ => by
    rw [lfm_eq, hfwd_nil, hbwd_nil, List.map_nil, List.map_nil, bigAnd_nil]
    have hT := Formula.isClosed_top
    exact ikt2_iff_trans
      (ikt2_iff_and_congr
        (ikt2_iff_refl (isClosed_bigAnd fun _ hm => hΘ _ (mem_localFormulas.mp hm)))
        (ikt2_and_top_l hT))
      (ikt2_and_top_r (isClosed_bigAnd fun _ hm => hΘ _ (mem_localFormulas.mp hm)))
  have hset : ∀ A, A ∈ localFormulas u (Γ + negCedent Δ) ↔
      A ∈ localFormulas u Γ ++ localFormulas u (negCedent Δ) := fun A => by
    simp only [List.mem_append, mem_localFormulas, Multiset.mem_add]
  have hsplit_lfm : IKt2Provable ((lfm u ∅ (Γ + negCedent Δ)).iff
      ((lfm u ∅ Γ).and (lfm u ∅ (negCedent Δ)))) := by
    have hL1 : ∀ A ∈ localFormulas u Γ, A.IsClosed := fun _ hm => hΓ _ (mem_localFormulas.mp hm)
    have hL2 : ∀ A ∈ localFormulas u (negCedent Δ), A.IsClosed :=
      fun _ hm => hΔ _ (mem_localFormulas.mp hm)
    have hL12 : ∀ A ∈ localFormulas u (Γ + negCedent Δ), A.IsClosed :=
      fun _ hm => (isClosedCedent_add.mpr ⟨hΓ, hΔ⟩) _ (mem_localFormulas.mp hm)
    have hLapp : ∀ A ∈ localFormulas u Γ ++ localFormulas u (negCedent Δ), A.IsClosed :=
      fun A hm => (List.mem_append.mp hm).elim (hL1 A) (hL2 A)
    exact ikt2_iff_trans (hlfm_loc (isClosedCedent_add.mpr ⟨hΓ, hΔ⟩))
      (ikt2_iff_trans (ikt2_bigAnd_set_iff hL12 hLapp hset)
        (ikt2_iff_trans (ikt2_bigAnd_append _ _ hL1 hL2)
          (ikt2_iff_symm (ikt2_iff_and_congr (hlfm_loc hΓ) (hlfm_loc hΔ)))))
  have hcur : IKt2Provable ((((lfm u ∅ Γ).and (lfm u ∅ (negCedent Δ))).imp .bot).imp
      ((lfm u ∅ Γ).imp (lfm u ∅ (negCedent Δ)).neg)) :=
    ikt2_and_curry (isClosed_lfm u ∅ hΓ) (isClosed_lfm u ∅ hΔ) Formula.isClosed_bot
  have hneg_add : Kt2Provable ((lfm u ∅ Γ).imp (lfm u ∅ (negCedent Δ)).neg) :=
    .mp (.ofIKt2 hcur) (.mp (.ofIKt2 (ikt2_iff_mp
      (ikt2_iff_imp_congr (ikt2_iff_mpr (ikt2_iff_symm hsplit_lfm) |> fun _ => hsplit_lfm)
        (ikt2_iff_refl Formula.isClosed_bot)))) hneg)
  have hrfm : Kt2Provable ((lfm u ∅ (negCedent Δ)).neg.imp (rfm u ∅ Δ)) :=
    kt2_iff_mp (kt2_neg_lfm_negCedent_iff_rfm u ∅ h.isClosed_right)
  rw [cfm_eq]
  exact .mp (.mp (.ofIKt2 (ikt2_imp_comp (isClosed_lfm u ∅ hΓ)
    (Formula.isClosed_neg (isClosed_lfm u ∅ hΔ)) (isClosed_rfm u ∅ h.isClosed_right))) hneg_add)
    hrfm

/-- Theorem `prop:axiomsoundness`, item 2 (`labelled-proofs-axiomat.tex` L16): if `ℓKt2 ⊢ A`
(with or without cut), then `Kt2 ⊢ A`. -/
theorem labKt2_axiomatic_soundness {cut : Bool} {A : Formula}
    (h : LabKt2.ProvableFormula cut A) : Kt2Provable A := by
  have hpoly : IsPolytreeSeq (∅ : RelCtx) (0 : Cedent) {⟨0, A⟩} := by
    refine ⟨⟨by simp, by simp, by simp, by simp [worldSymsRel_empty]⟩, ?_⟩
    intro u hu v hv
    simp only [worldSymsRel_empty, worldSymsCedent_zero, worldSymsCedent_singleton,
      Finset.union_empty, Finset.empty_union, Finset.mem_singleton] at hu hv
    subst hu; subst hv; exact Connected.refl _ _
  have hcfm := labKt2_cfm_sound_empty_lhs hpoly h (u := 0) (by simp [worldSymsCedent_singleton])
  rw [cfm_eq] at hcfm
  have hA : A.IsClosed := h.isClosed_right ⟨0, A⟩ (Multiset.mem_singleton_self _)
  have hL_top : IKt2Provable ((lfm 0 ∅ (0 : Cedent)).iff Formula.top) := by
    have hfwd : fwdNeighbors 0 ∅ = [] := by
      cases hf : fwdNeighbors 0 ∅ with
      | nil => rfl
      | cons v _ =>
        exact absurd (mem_fwdNeighbors.mp (hf ▸ List.mem_cons_self)) (Finset.notMem_empty _)
    have hbwd : bwdNeighbors 0 ∅ = [] := by
      cases hb : bwdNeighbors 0 ∅ with
      | nil => rfl
      | cons v _ =>
        exact absurd (mem_bwdNeighbors.mp (hb ▸ List.mem_cons_self)) (Finset.notMem_empty _)
    have hloc : localFormulas 0 (0 : Cedent) = [] := by
      cases hl : localFormulas 0 (0 : Cedent) with
      | nil => rfl
      | cons B _ =>
        exact absurd (mem_localFormulas.mp (hl ▸ List.mem_cons_self)) (Multiset.notMem_zero _)
    rw [lfm_eq, hloc, hfwd, hbwd, List.map_nil, List.map_nil, bigAnd_nil]
    exact ikt2_iff_trans
      (ikt2_and_top_l (Formula.isClosed_and Formula.isClosed_top Formula.isClosed_top))
      (ikt2_and_top_l Formula.isClosed_top)
  have hR_eq : IKt2Provable ((rfm 0 ∅ {⟨0, A⟩}).iff A) := by
    have hfwd : fwdNeighbors 0 ∅ = [] := by
      cases hf : fwdNeighbors 0 ∅ with
      | nil => rfl
      | cons v _ =>
        exact absurd (mem_fwdNeighbors.mp (hf ▸ List.mem_cons_self)) (Finset.notMem_empty _)
    have hbwd : bwdNeighbors 0 ∅ = [] := by
      cases hb : bwdNeighbors 0 ∅ with
      | nil => rfl
      | cons v _ =>
        exact absurd (mem_bwdNeighbors.mp (hb ▸ List.mem_cons_self)) (Finset.notMem_empty _)
    have hloc : ∀ B, B ∈ localFormulas 0 {⟨0, A⟩} ↔ B ∈ [A] := fun B => by
      simp [mem_localFormulas]
    have hloc_iff : IKt2Provable ((bigOr (localFormulas 0 {⟨0, A⟩})).iff (A.or Formula.bot)) := by
      refine ikt2_iff_intro ?_ ?_
      · refine ikt2_bigOr_imp (Formula.isClosed_or hA Formula.isClosed_bot)
          (fun B hB => by have h' := (hloc B).mp hB; simp only [List.mem_singleton] at h'; rwa [h'])
          (fun B hB => ?_)
        have h' : B = A := by simpa using (hloc B).mp hB
        subst h'; exact ikt2_or_intro_l hA Formula.isClosed_bot
      · exact ikt2_or_elim_imp
          (ikt2_mem_bigOr (fun B hB => by
              have h' := (hloc B).mp hB; simp only [List.mem_singleton] at h'; rwa [h'])
            ((hloc A).mpr List.mem_cons_self))
          (ikt2_bot_elim (isClosed_bigOr fun B hB => by
            have h' := (hloc B).mp hB; simp only [List.mem_singleton] at h'; rwa [h']))
    rw [rfm_eq, hfwd, hbwd, List.map_nil, List.map_nil, bigOr_nil]
    have hBB : IKt2Provable ((Formula.bot.or Formula.bot).iff Formula.bot) :=
      ikt2_or_bot_l Formula.isClosed_bot
    exact ikt2_iff_trans
      (ikt2_iff_or_congr (ikt2_iff_trans hloc_iff (ikt2_or_bot_r hA)) hBB)
      (ikt2_or_bot_r hA)
  exact .mp (.mp (.ofIKt2 (ikt2_iff_mp (ikt2_iff_imp_congr hL_top hR_eq))) hcfm) (.ofIKt2 ikt2_top)

end

end Papers.arxiv_2602_06253
