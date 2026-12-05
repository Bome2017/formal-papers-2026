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

public import Papers.arxiv_2602_06253.SequentAdmissibility

/-!
# Polytree Sequents and Tree-Like Derivations

Formalizes Section 7.1 of `arXiv:2602.06253v1`:
- polytree relational contexts (`IsPolytreeRel`) and polytree sequents (`IsPolytreeSeq`);
- tree-like single-succedent (`TreeLabIKt2`) and classical (`TreeLabKt2`) labelled calculi;
- the tree-like derivation theorem `lem:tree-like` (`labIKt2_tree_like`, `labKt2_tree_like`).
-/

namespace Papers.arxiv_2602_06253

public section

/-! ### Polytrees and Tree-Like Derivations (Section 7.1) -/

/-- A relational context `R` encodes a polytree when it has no self-loops, no 2-cycles, every
edge is a bridge, and all world symbols occurring in `R` are connected in `R`. -/
@[expose] public def IsPolytreeRel (R : RelCtx) : Prop :=
  (∀ a ∈ R, a.src ≠ a.dst) ∧
  (∀ a ∈ R, ⟨a.dst, a.src⟩ ∉ R) ∧
  (∀ a ∈ R, ¬ Connected (R.erase a) a.src a.dst) ∧
  (∀ u ∈ worldSymsRel R, ∀ v ∈ worldSymsRel R, Connected R u v)

/-- A labelled sequent `R | Γ ⇒ Δ` is a polytree sequent when `R` is a polytree and all world
symbols appearing in `R`, `Γ`, and `Δ` are connected in `R`. -/
@[expose] public def IsPolytreeSeq (R : RelCtx) (Γ Δ : Cedent) : Prop :=
  IsPolytreeRel R ∧
  ∀ u ∈ worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ,
    ∀ v ∈ worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ,
      Connected R u v

private theorem isPolytreeSeq_of_subset {R : RelCtx} {Γ Γ' Δ Δ' : Cedent}
    (h : IsPolytreeSeq R Γ Δ)
    (hsub : worldSymsRel R ∪ worldSymsCedent Γ' ∪ worldSymsCedent Δ' ⊆
      worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ) : IsPolytreeSeq R Γ' Δ' :=
  ⟨h.1, fun _ hu _ hv => h.2 _ (hsub hu) _ (hsub hv)⟩

private theorem mem_worldSymsRel_renameWorldRel {f : WorldSym → WorldSym} {R : RelCtx}
    {w : WorldSym} : w ∈ worldSymsRel (renameWorldRel f R) ↔ ∃ u ∈ worldSymsRel R, f u = w := by
  simp only [mem_worldSymsRel, mem_renameWorldRel]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl | rfl⟩
    · exact ⟨b.src, ⟨b, hb, Or.inl rfl⟩, rfl⟩
    · exact ⟨b.dst, ⟨b, hb, Or.inr rfl⟩, rfl⟩
  · rintro ⟨_, ⟨b, hb, rfl | rfl⟩, rfl⟩
    · exact ⟨b.renameWorld f, ⟨b, hb, rfl⟩, Or.inl rfl⟩
    · exact ⟨b.renameWorld f, ⟨b, hb, rfl⟩, Or.inr rfl⟩

private theorem mem_worldSymsCedent_renameWorldCedent {f : WorldSym → WorldSym} {Γ : Cedent}
    {w : WorldSym} :
    w ∈ worldSymsCedent (renameWorldCedent f Γ) ↔ ∃ u ∈ worldSymsCedent Γ, f u = w := by
  simp only [mem_worldSymsCedent, mem_renameWorldCedent]
  constructor
  · rintro ⟨_, ⟨⟨u, A⟩, h, rfl⟩, rfl⟩
    exact ⟨u, ⟨⟨u, A⟩, h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨u, A⟩, h, rfl⟩, rfl⟩
    exact ⟨⟨f u, A⟩, ⟨⟨u, A⟩, h, rfl⟩, rfl⟩

private theorem connected_insert_self {R : RelCtx} {v x y : WorldSym}
    (h : Connected (insert ⟨v, v⟩ R) x y) : Connected R x y := by
  induction h with
  | rel _ _ hab =>
    rcases Finset.mem_insert.mp hab with hl | haR
    · cases hl; exact Connected.refl R v
    · exact Connected.rel haR
  | refl a => exact Connected.refl R a
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- A world symbol not appearing in `R` is connected in `R` only to itself. -/
theorem connected_not_mem_iff {R : RelCtx} {u v : WorldSym}
    (hu : u ∉ worldSymsRel R) : Connected R u v ↔ u = v := by
  refine ⟨fun h => ?_, fun h => h ▸ Connected.refl R u⟩
  have hinv : ∀ {x y : WorldSym}, Connected R x y →
      (x ∉ worldSymsRel R → x = y) ∧ (y ∉ worldSymsRel R → x = y) := by
    intro x y hxy
    induction hxy with
    | rel _ _ hab => exact ⟨fun ha => absurd (src_mem_worldSymsRel hab) ha,
                           fun hb => absurd (dst_mem_worldSymsRel hab) hb⟩
    | refl _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | symm _ _ _ ih => exact ⟨fun hb => (ih.2 hb).symm, fun ha => (ih.1 ha).symm⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      exact ⟨fun ha => by have h1 := ih1.1 ha; subst h1; exact ih2.1 ha,
             fun hc => by have h2 := ih2.2 hc; subst h2; exact ih1.2 hc⟩
  exact (hinv h).1 hu

private theorem connected_mem_worldSymsRel {R : RelCtx} {u x : WorldSym}
    (hconn : Connected R u x) (hx : x ∈ worldSymsRel R) : u ∈ worldSymsRel R := by
  by_contra hu; rw [connected_not_mem_iff hu] at hconn; subst hconn; exact hu hx

private theorem isPolytreeRel_insert_fresh {R : RelCtx} {x y : WorldSym} {a : RelAtom}
    (ha : a = ⟨x, y⟩ ∨ a = ⟨y, x⟩) (hR : IsPolytreeRel R) (hxy : x ≠ y)
    (hyR : y ∉ worldSymsRel R) (hxR : x ∈ worldSymsRel R ∨ R = ∅) :
    IsPolytreeRel (insert a R) := by
  have ha_not : a ∉ R := fun hm => by
    rcases ha with rfl | rfl <;> [exact hyR (dst_mem_worldSymsRel hm);
      exact hyR (src_mem_worldSymsRel hm)]
  have ha_ne : a.src ≠ a.dst := by rcases ha with rfl | rfl <;> [exact hxy; exact hxy.symm]
  have hrev_not : ⟨a.dst, a.src⟩ ∉ R := fun hm => by
    rcases ha with rfl | rfl <;> [exact hyR (src_mem_worldSymsRel hm);
      exact hyR (dst_mem_worldSymsRel hm)]
  refine ⟨fun b hb => (Finset.mem_insert.mp hb).elim (fun h => h ▸ ha_ne) (hR.1 b),
    fun b hb hr => ?_, fun b hb hconn => ?_, fun u hu v hv => ?_⟩
  · rcases Finset.mem_insert.mp hr with hr_a | hr_R <;>
      rcases Finset.mem_insert.mp hb with rfl | hbR
    · exact ha_ne (congrArg RelAtom.src hr_a).symm
    · have hba : b = ⟨a.dst, a.src⟩ := by
        ext <;> [exact congrArg RelAtom.dst hr_a; exact congrArg RelAtom.src hr_a]
      exact hrev_not (hba ▸ hbR)
    · exact hrev_not hr_R
    · exact hR.2.1 b hbR hr_R
  · rcases Finset.mem_insert.mp hb with rfl | hbR
    · rw [Finset.erase_insert ha_not] at hconn
      rcases ha with rfl | rfl <;>
        [exact hxy ((connected_not_mem_iff hyR).mp hconn.symm).symm;
         exact hxy ((connected_not_mem_iff hyR).mp hconn).symm]
    · rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha_not hbR)] at hconn
      let f : WorldSym → WorldSym := fun z => if z = y then x else z
      have hmap := Connected.map f hconn
      have hf_src : f b.src = b.src :=
        ite_eq_right_iff.mpr fun h => absurd (h ▸ src_mem_worldSymsRel hbR) hyR
      have hf_dst : f b.dst = b.dst :=
        ite_eq_right_iff.mpr fun h => absurd (h ▸ dst_mem_worldSymsRel hbR) hyR
      have hf_erase : renameWorldRel f (R.erase b) = R.erase b := by
        rw [renameWorldRel_congr (f := f) (g := _root_.id) fun w hw =>
            ite_eq_right_iff.mpr fun (h : w = y) =>
              absurd (h ▸ worldSymsRel_mono (Finset.erase_subset b R) hw) hyR,
          renameWorldRel_id]
      have hf_a : a.renameWorld f = ⟨x, x⟩ := by
        have hfx : f x = x := ite_eq_right_iff.mpr fun h => absurd h hxy
        have hfy : f y = x := by simp [f]
        rcases ha with rfl | rfl <;> simp [hfx, hfy]
      rw [renameWorldRel_insert, hf_a, hf_erase, hf_src, hf_dst] at hmap
      exact hR.2.2.1 b hbR (connected_insert_self hmap)
  · have hconn_ax : ∀ z ∈ worldSymsRel (insert a R), Connected (insert a R) z x := by
      intro z hz; rw [worldSymsRel_insert] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz
      have hxy_c : Connected (insert a R) x y := by
        rcases ha with rfl | rfl <;> [exact Connected.rel (Finset.mem_insert_self _ _);
          exact (Connected.rel (Finset.mem_insert_self _ _)).symm]
      rcases hz with hz_a | hzR
      · have hzx : z = x ∨ z = y := by rcases ha with rfl | rfl <;> [exact hz_a; exact hz_a.symm]
        exact hzx.elim (fun h => h ▸ Connected.refl _ _) fun h => h ▸ hxy_c.symm
      · rcases hxR with hx_mem | rfl
        · exact (hR.2.2.2 z hzR x hx_mem).mono (Finset.subset_insert a R)
        · simp at hzR
    exact (hconn_ax u hu).trans (hconn_ax v hv).symm

private theorem isPolytreeSeq_insert_fresh {R : RelCtx} {Γ Δ : Cedent} {x y : WorldSym}
    {a : RelAtom} (ha : a = ⟨x, y⟩ ∨ a = ⟨y, x⟩) (hseq : IsPolytreeSeq R Γ Δ)
    (hx_in : x ∈ worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ)
    (hxy : x ≠ y) (hyR : y ∉ worldSymsRel R) :
    IsPolytreeSeq (insert a R) Γ ({⟨y, Formula.top⟩} + Δ) := by
  have hxR : x ∈ worldSymsRel R ∨ R = ∅ := by
    by_cases hne : R = ∅
    · exact Or.inr hne
    · rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨b, hb⟩
      have hxb := hseq.2 x hx_in b.src (Finset.mem_union_left _ (Finset.mem_union_left _
        (src_mem_worldSymsRel hb)))
      exact Or.inl (connected_mem_worldSymsRel hxb (src_mem_worldSymsRel hb))
  refine ⟨isPolytreeRel_insert_fresh ha hseq.1 hxy hyR hxR, ?_⟩
  have hax : Connected (insert a R) y x := by
    rcases ha with rfl | rfl <;> [exact (Connected.rel (Finset.mem_insert_self _ _)).symm;
      exact Connected.rel (Finset.mem_insert_self _ _)]
  have hc : ∀ z ∈ worldSymsRel (insert a R) ∪ worldSymsCedent Γ ∪
      worldSymsCedent ({⟨y, Formula.top⟩} + Δ), Connected (insert a R) z x := by
    intro z hz
    simp only [Finset.mem_union, worldSymsRel_insert, worldSymsCedent_add,
      worldSymsCedent_singleton, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ((((hz1 | hz2) | hzR) | hzG) | (rfl | hzD))
    · rcases ha with rfl | rfl <;> [subst hz1; subst hz1] <;> [exact Connected.refl _ _; exact hax]
    · rcases ha with rfl | rfl <;> [subst hz2; subst hz2] <;> [exact hax; exact Connected.refl _ _]
    · exact (hseq.2 z (Finset.mem_union_left _ (Finset.mem_union_left _ hzR)) x hx_in).mono
        (Finset.subset_insert a R)
    · exact (hseq.2 z (Finset.mem_union_left _ (Finset.mem_union_right _ hzG)) x hx_in).mono
        (Finset.subset_insert a R)
    · exact hax
    · exact (hseq.2 z (Finset.mem_union_right _ hzD) x hx_in).mono (Finset.subset_insert a R)
  exact fun u hu v hv => (hc u hu).trans (hc v hv).symm

/-- Tree-like single-succedent intuitionistic labelled calculus where every node sequent
satisfies `IsPolytreeSeq`. -/
inductive TreeLabIKt2 (cut : Bool) : RelCtx → Cedent → LabFormula → Prop
  | id {R : RelCtx} {v : WorldSym} {A : Formula} :
      A.IsClosed → IsPolytreeSeq R {⟨v, A⟩} {⟨v, A⟩} → TreeLabIKt2 cut R {⟨v, A⟩} ⟨v, A⟩
  | cut {R : RelCtx} {Γ Γ' : Cedent} {v : WorldSym} {A : Formula} {lf : LabFormula} :
      cut = true → IsPolytreeSeq R (Γ + Γ') {lf} →
      TreeLabIKt2 cut R Γ ⟨v, A⟩ → TreeLabIKt2 cut R (⟨v, A⟩ ::ₘ Γ') lf →
      TreeLabIKt2 cut R (Γ + Γ') lf
  | wkL {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} {lf : LabFormula} :
      A.IsClosed → IsPolytreeSeq R (⟨v, A⟩ ::ₘ Γ) {lf} →
      TreeLabIKt2 cut R Γ lf → TreeLabIKt2 cut R (⟨v, A⟩ ::ₘ Γ) lf
  | cntrL {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} {lf : LabFormula} :
      IsPolytreeSeq R (⟨v, A⟩ ::ₘ Γ) {lf} →
      TreeLabIKt2 cut R (⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ Γ) lf → TreeLabIKt2 cut R (⟨v, A⟩ ::ₘ Γ) lf
  | impL {R : RelCtx} {Γ Γ' : Cedent} {v : WorldSym} {A B : Formula} {lf : LabFormula} :
      IsPolytreeSeq R (⟨v, .imp A B⟩ ::ₘ (Γ + Γ')) {lf} →
      TreeLabIKt2 cut R Γ ⟨v, A⟩ → TreeLabIKt2 cut R (⟨v, B⟩ ::ₘ Γ') lf →
      TreeLabIKt2 cut R (⟨v, .imp A B⟩ ::ₘ (Γ + Γ')) lf
  | impR {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A B : Formula} :
      IsPolytreeSeq R Γ {⟨v, .imp A B⟩} →
      TreeLabIKt2 cut R (⟨v, A⟩ ::ₘ Γ) ⟨v, B⟩ → TreeLabIKt2 cut R Γ ⟨v, .imp A B⟩
  | allL {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A C : Formula} {lf : LabFormula} :
      A.ClosedAt 1 → C.IsClosed → IsPolytreeSeq R (⟨v, .all A⟩ ::ₘ Γ) {lf} →
      TreeLabIKt2 cut R (⟨v, A.subst0 C⟩ ::ₘ Γ) lf → TreeLabIKt2 cut R (⟨v, .all A⟩ ::ₘ Γ) lf
  | allR {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} {P : ℕ} :
      A.ClosedAt 1 → P ∉ propSymsCedent Γ → P ∉ A.propSyms →
      IsPolytreeSeq R Γ {⟨v, .all A⟩} →
      TreeLabIKt2 cut R Γ ⟨v, A.subst0 (.prop P)⟩ → TreeLabIKt2 cut R Γ ⟨v, .all A⟩
  | boxL {R : RelCtx} {Γ : Cedent} {v w : WorldSym} {A : Formula} {lf : LabFormula} :
      ⟨v, w⟩ ∈ R → IsPolytreeSeq R (⟨v, .box A⟩ ::ₘ Γ) {lf} →
      TreeLabIKt2 cut R (⟨w, A⟩ ::ₘ Γ) lf → TreeLabIKt2 cut R (⟨v, .box A⟩ ::ₘ Γ) lf
  | boxR {R : RelCtx} {Γ : Cedent} {v w : WorldSym} {A : Formula} :
      w ∉ worldSymsRel R → w ∉ worldSymsCedent Γ → w ≠ v →
      IsPolytreeSeq R Γ {⟨v, .box A⟩} →
      TreeLabIKt2 cut (insert ⟨v, w⟩ R) Γ ⟨w, A⟩ → TreeLabIKt2 cut R Γ ⟨v, .box A⟩
  | bboxL {R : RelCtx} {Γ : Cedent} {u v : WorldSym} {A : Formula} {lf : LabFormula} :
      ⟨u, v⟩ ∈ R → IsPolytreeSeq R (⟨v, .bbox A⟩ ::ₘ Γ) {lf} →
      TreeLabIKt2 cut R (⟨u, A⟩ ::ₘ Γ) lf → TreeLabIKt2 cut R (⟨v, .bbox A⟩ ::ₘ Γ) lf
  | bboxR {R : RelCtx} {Γ : Cedent} {u v : WorldSym} {A : Formula} :
      u ∉ worldSymsRel R → u ∉ worldSymsCedent Γ → u ≠ v →
      IsPolytreeSeq R Γ {⟨v, .bbox A⟩} →
      TreeLabIKt2 cut (insert ⟨u, v⟩ R) Γ ⟨u, A⟩ → TreeLabIKt2 cut R Γ ⟨v, .bbox A⟩

/-- Tree-like classical labelled calculus where every node sequent satisfies `IsPolytreeSeq`. -/
inductive TreeLabKt2 (cut : Bool) : RelCtx → Cedent → Cedent → Prop
  | id {R : RelCtx} {v : WorldSym} {A : Formula} :
      A.IsClosed → IsPolytreeSeq R {⟨v, A⟩} {⟨v, A⟩} → TreeLabKt2 cut R {⟨v, A⟩} {⟨v, A⟩}
  | cut {R : RelCtx} {Γ Γ' Δ Δ' : Cedent} {v : WorldSym} {A : Formula} :
      cut = true → IsPolytreeSeq R (Γ + Γ') (Δ + Δ') →
      TreeLabKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ) → TreeLabKt2 cut R (⟨v, A⟩ ::ₘ Γ') Δ' →
      TreeLabKt2 cut R (Γ + Γ') (Δ + Δ')
  | wkL {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} :
      A.IsClosed → IsPolytreeSeq R (⟨v, A⟩ ::ₘ Γ) Δ →
      TreeLabKt2 cut R Γ Δ → TreeLabKt2 cut R (⟨v, A⟩ ::ₘ Γ) Δ
  | wkR {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} :
      A.IsClosed → IsPolytreeSeq R Γ (⟨v, A⟩ ::ₘ Δ) →
      TreeLabKt2 cut R Γ Δ → TreeLabKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ)
  | cntrL {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} :
      IsPolytreeSeq R (⟨v, A⟩ ::ₘ Γ) Δ →
      TreeLabKt2 cut R (⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ Γ) Δ → TreeLabKt2 cut R (⟨v, A⟩ ::ₘ Γ) Δ
  | cntrR {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} :
      IsPolytreeSeq R Γ (⟨v, A⟩ ::ₘ Δ) →
      TreeLabKt2 cut R Γ (⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ Δ) → TreeLabKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ)
  | impL {R : RelCtx} {Γ Γ' Δ Δ' : Cedent} {v : WorldSym} {A B : Formula} :
      IsPolytreeSeq R (⟨v, .imp A B⟩ ::ₘ (Γ + Γ')) (Δ + Δ') →
      TreeLabKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ) → TreeLabKt2 cut R (⟨v, B⟩ ::ₘ Γ') Δ' →
      TreeLabKt2 cut R (⟨v, .imp A B⟩ ::ₘ (Γ + Γ')) (Δ + Δ')
  | impR {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A B : Formula} :
      IsPolytreeSeq R Γ (⟨v, .imp A B⟩ ::ₘ Δ) →
      TreeLabKt2 cut R (⟨v, A⟩ ::ₘ Γ) (⟨v, B⟩ ::ₘ Δ) → TreeLabKt2 cut R Γ (⟨v, .imp A B⟩ ::ₘ Δ)
  | allL {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A C : Formula} :
      A.ClosedAt 1 → C.IsClosed → IsPolytreeSeq R (⟨v, .all A⟩ ::ₘ Γ) Δ →
      TreeLabKt2 cut R (⟨v, A.subst0 C⟩ ::ₘ Γ) Δ → TreeLabKt2 cut R (⟨v, .all A⟩ ::ₘ Γ) Δ
  | allR {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} {P : ℕ} :
      A.ClosedAt 1 → P ∉ propSymsCedent Γ → P ∉ propSymsCedent Δ → P ∉ A.propSyms →
      IsPolytreeSeq R Γ (⟨v, .all A⟩ ::ₘ Δ) →
      TreeLabKt2 cut R Γ (⟨v, A.subst0 (.prop P)⟩ ::ₘ Δ) → TreeLabKt2 cut R Γ (⟨v, .all A⟩ ::ₘ Δ)
  | boxL {R : RelCtx} {Γ Δ : Cedent} {v w : WorldSym} {A : Formula} :
      ⟨v, w⟩ ∈ R → IsPolytreeSeq R (⟨v, .box A⟩ ::ₘ Γ) Δ →
      TreeLabKt2 cut R (⟨w, A⟩ ::ₘ Γ) Δ → TreeLabKt2 cut R (⟨v, .box A⟩ ::ₘ Γ) Δ
  | boxR {R : RelCtx} {Γ Δ : Cedent} {v w : WorldSym} {A : Formula} :
      w ∉ worldSymsRel R → w ∉ worldSymsCedent Γ → w ∉ worldSymsCedent Δ → w ≠ v →
      IsPolytreeSeq R Γ (⟨v, .box A⟩ ::ₘ Δ) →
      TreeLabKt2 cut (insert ⟨v, w⟩ R) Γ (⟨w, A⟩ ::ₘ Δ) → TreeLabKt2 cut R Γ (⟨v, .box A⟩ ::ₘ Δ)
  | bboxL {R : RelCtx} {Γ Δ : Cedent} {u v : WorldSym} {A : Formula} :
      ⟨u, v⟩ ∈ R → IsPolytreeSeq R (⟨v, .bbox A⟩ ::ₘ Γ) Δ →
      TreeLabKt2 cut R (⟨u, A⟩ ::ₘ Γ) Δ → TreeLabKt2 cut R (⟨v, .bbox A⟩ ::ₘ Γ) Δ
  | bboxR {R : RelCtx} {Γ Δ : Cedent} {u v : WorldSym} {A : Formula} :
      u ∉ worldSymsRel R → u ∉ worldSymsCedent Γ → u ∉ worldSymsCedent Δ → u ≠ v →
      IsPolytreeSeq R Γ (⟨v, .bbox A⟩ ::ₘ Δ) →
      TreeLabKt2 cut (insert ⟨u, v⟩ R) Γ (⟨u, A⟩ ::ₘ Δ) → TreeLabKt2 cut R Γ (⟨v, .bbox A⟩ ::ₘ Δ)

/-- Every `TreeLabIKt2` derivation embeds into `LabIKt2`. -/
theorem TreeLabIKt2.toLabIKt2 {cut : Bool} {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : TreeLabIKt2 cut R Γ lf) : LabIKt2 cut R Γ lf := by
  induction h with
  | id hA _ => exact .id hA
  | cut hc _ _ _ ih1 ih2 => exact .cut hc ih1 ih2
  | wkL hA _ _ ih => exact .wkL hA ih
  | cntrL _ _ ih => exact .cntrL ih
  | impL _ _ _ ih1 ih2 => exact .impL ih1 ih2
  | impR _ _ ih => exact .impR ih
  | allL hA hC _ _ ih => exact .allL hA hC ih
  | allR hA hΓ hA' _ _ ih => exact .allR hA hΓ hA' ih
  | boxL hr _ _ ih => exact .boxL hr ih
  | boxR hR hΓ hv _ _ ih => exact .boxR hR hΓ hv ih
  | bboxL hr _ _ ih => exact .bboxL hr ih
  | bboxR hR hΓ hv _ _ ih => exact .bboxR hR hΓ hv ih

/-- Every `TreeLabIKt2` sequent satisfies `IsPolytreeSeq`. -/
theorem TreeLabIKt2.isPolytreeSeq {cut : Bool} {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : TreeLabIKt2 cut R Γ lf) : IsPolytreeSeq R Γ {lf} := by
  cases h with
  | id _ hp | cut _ hp _ _ | wkL _ hp _ | cntrL hp _ | impL hp _ _ | impR hp _
  | allL _ _ hp _ | allR _ _ _ hp _ | boxL _ hp _ | boxR _ _ _ hp _
  | bboxL _ hp _ | bboxR _ _ _ hp _ => exact hp

/-- Every `TreeLabKt2` derivation embeds into `LabKt2`. -/
theorem TreeLabKt2.toLabKt2 {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (h : TreeLabKt2 cut R Γ Δ) : LabKt2 cut R Γ Δ := by
  induction h with
  | id hA _ => exact .id hA
  | cut hc _ _ _ ih1 ih2 => exact .cut hc ih1 ih2
  | wkL hA _ _ ih => exact .wkL hA ih
  | wkR hA _ _ ih => exact .wkR hA ih
  | cntrL _ _ ih => exact .cntrL ih
  | cntrR _ _ ih => exact .cntrR ih
  | impL _ _ _ ih1 ih2 => exact .impL ih1 ih2
  | impR _ _ ih => exact .impR ih
  | allL hA hC _ _ ih => exact .allL hA hC ih
  | allR hA hΓ hΔ hA' _ _ ih => exact .allR hA hΓ hΔ hA' ih
  | boxL hr _ _ ih => exact .boxL hr ih
  | boxR hR hΓ hΔ hv _ _ ih => exact .boxR hR hΓ hΔ hv ih
  | bboxL hr _ _ ih => exact .bboxL hr ih
  | bboxR hR hΓ hΔ hv _ _ ih => exact .bboxR hR hΓ hΔ hv ih

/-- Every `TreeLabKt2` sequent satisfies `IsPolytreeSeq`. -/
theorem TreeLabKt2.isPolytreeSeq {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (h : TreeLabKt2 cut R Γ Δ) : IsPolytreeSeq R Γ Δ := by
  cases h with
  | id _ hp | cut _ hp _ _ | wkL _ hp _ | wkR _ hp _ | cntrL hp _ | cntrR hp _
  | impL hp _ _ | impR hp _ | allL _ _ hp _ | allR _ _ _ _ hp _ | boxL _ hp _
  | boxR _ _ _ _ hp _ | bboxL _ hp _ | bboxR _ _ _ _ hp _ => exact hp

private theorem renameWorld_fresh_step {R : RelCtx} {Γ Δ : Cedent} (f : WorldSym → WorldSym)
    {v w : WorldSym} (hwR : w ∉ worldSymsRel R) (hwΓ : w ∉ worldSymsCedent Γ)
    (hwΔ : w ∉ worldSymsCedent Δ) (hwv : w ≠ v) :
    ∃ (w' : WorldSym) (f' : WorldSym → WorldSym),
      w' ∉ worldSymsRel (renameWorldRel f R) ∧ w' ∉ worldSymsCedent (renameWorldCedent f Γ) ∧
      w' ∉ worldSymsCedent (renameWorldCedent f Δ) ∧ w' ≠ f v ∧
      renameWorldRel f' (insert ⟨v, w⟩ R) = insert ⟨f v, w'⟩ (renameWorldRel f R) ∧
      renameWorldRel f' (insert ⟨w, v⟩ R) = insert ⟨w', f v⟩ (renameWorldRel f R) ∧
      renameWorldCedent f' Γ = renameWorldCedent f Γ ∧
      renameWorldCedent f' Δ = renameWorldCedent f Δ ∧ f' w = w' := by
  let S := worldSymsRel (renameWorldRel f R) ∪ worldSymsCedent (renameWorldCedent f Γ) ∪
    worldSymsCedent (renameWorldCedent f Δ) ∪ {f v}
  have hS := Formula.freshNat_not_mem S
  simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at hS
  let w' := Formula.freshNat S
  let f' : WorldSym → WorldSym := fun x => if x = w then w' else f x
  have hR : renameWorldRel f' R = renameWorldRel f R :=
    renameWorldRel_congr fun _ hx => ite_eq_right_iff.mpr fun h => absurd (h ▸ hx) hwR
  have hΓ : renameWorldCedent f' Γ = renameWorldCedent f Γ :=
    renameWorldCedent_congr fun _ hx => ite_eq_right_iff.mpr fun h => absurd (h ▸ hx) hwΓ
  have hΔ : renameWorldCedent f' Δ = renameWorldCedent f Δ :=
    renameWorldCedent_congr fun _ hx => ite_eq_right_iff.mpr fun h => absurd (h ▸ hx) hwΔ
  have hv : f' v = f v := ite_eq_right_iff.mpr fun h => absurd h hwv.symm
  have hw : f' w = w' := by simp [f']
  refine ⟨w', f', hS.1.1.1, hS.1.1.2, hS.1.2, hS.2, ?_, ?_, hΓ, hΔ, hw⟩ <;>
    rw [renameWorldRel_insert, RelAtom.renameWorld_mk, hR, hv, hw]

private theorem isPolytreeSeq_singleton_insert {R : RelCtx} {Γ Δ : Cedent} (u₀ : WorldSym)
    (hpoly : IsPolytreeSeq R Γ Δ)
    (hu₀ : u₀ ∈ worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ ∨
      worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ = ∅)
    {Γ' Δ' : Cedent} (hΓ' : worldSymsCedent Γ' ⊆ insert u₀ (worldSymsCedent Γ))
    (hΔ' : worldSymsCedent Δ' ⊆ insert u₀ (worldSymsCedent Δ)) : IsPolytreeSeq R Γ' Δ' := by
  refine ⟨hpoly.1, fun u hu v hv => ?_⟩
  rcases hu₀ with hu₀ | hE
  · have sub : ∀ z ∈ worldSymsRel R ∪ worldSymsCedent Γ' ∪ worldSymsCedent Δ',
        z ∈ worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ := fun z hz => by
      simp only [Finset.mem_union] at hz hu₀ ⊢
      rcases hz with (h | h) | h
      · exact Or.inl (Or.inl h)
      · rcases Finset.mem_insert.mp (hΓ' h) with rfl | h' <;> [exact hu₀; exact Or.inl (Or.inr h')]
      · rcases Finset.mem_insert.mp (hΔ' h) with rfl | h' <;> [exact hu₀; exact Or.inr h']
    exact hpoly.2 u (sub u hu) v (sub v hv)
  · have eq0 : ∀ z ∈ worldSymsRel R ∪ worldSymsCedent Γ' ∪ worldSymsCedent Δ', z = u₀ :=
      fun z hz => by
        have hn := Finset.eq_empty_iff_forall_notMem.mp hE z
        simp only [Finset.mem_union, not_or] at hn hz
        rcases hz with (h | h) | h
        · exact absurd h hn.1.1
        · exact (Finset.mem_insert.mp (hΓ' h)).elim id fun h' => absurd h' hn.1.2
        · exact (Finset.mem_insert.mp (hΔ' h)).elim id fun h' => absurd h' hn.2
    rw [eq0 u hu, eq0 v hv]; exact Connected.refl R u₀

private theorem isPolytreeSeq_fresh_edge {R : RelCtx} {Γ Δ : Cedent} {v w : WorldSym}
    {a : RelAtom} (ha : a = ⟨v, w⟩ ∨ a = ⟨w, v⟩) {B C : Formula}
    (hseq : IsPolytreeSeq R Γ (⟨v, B⟩ ::ₘ Δ)) (hwR : w ∉ worldSymsRel R) (hwv : w ≠ v) :
    IsPolytreeSeq (insert a R) Γ (⟨w, C⟩ ::ₘ Δ) :=
  isPolytreeSeq_of_subset
    (isPolytreeSeq_insert_fresh ha hseq (Finset.mem_union_right _ (by
      rw [worldSymsCedent_cons]; exact Finset.mem_insert_self _ _)) hwv.symm hwR)
    fun _ hz => by
      simp only [Finset.mem_union, worldSymsCedent_add, worldSymsCedent_singleton,
        worldSymsCedent_cons, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto

private theorem exists_cut_witness_map {R : RelCtx} {Γ₁ Γ₂ Δ₁ Δ₂ : Cedent}
    (f : WorldSym → WorldSym) (v : WorldSym) :
    ∃ g : WorldSym → WorldSym,
      renameWorldRel g R = renameWorldRel f R ∧
      renameWorldCedent g Γ₁ = renameWorldCedent f Γ₁ ∧
      renameWorldCedent g Γ₂ = renameWorldCedent f Γ₂ ∧
      renameWorldCedent g Δ₁ = renameWorldCedent f Δ₁ ∧
      renameWorldCedent g Δ₂ = renameWorldCedent f Δ₂ ∧
      (let S := worldSymsRel (renameWorldRel f R) ∪
         worldSymsCedent (renameWorldCedent f Γ₁ + renameWorldCedent f Γ₂) ∪
         worldSymsCedent (renameWorldCedent f Δ₁ + renameWorldCedent f Δ₂)
       g v ∈ S ∨ S = ∅) := by
  let S := worldSymsRel (renameWorldRel f R) ∪
    worldSymsCedent (renameWorldCedent f Γ₁ + renameWorldCedent f Γ₂) ∪
    worldSymsCedent (renameWorldCedent f Δ₁ + renameWorldCedent f Δ₂)
  by_cases hmem : f v ∈ S
  · exact ⟨f, rfl, rfl, rfl, rfl, rfl, Or.inl hmem⟩
  · rcases Finset.eq_empty_or_nonempty S with hS | ⟨u₀, hu₀⟩
    · exact ⟨f, rfl, rfl, rfl, rfl, rfl, Or.inr hS⟩
    · have rC : ∀ Γ, f v ∉ worldSymsCedent (renameWorldCedent f Γ) →
          renameWorldCedent (fun x => if f x = f v then u₀ else f x) Γ =
            renameWorldCedent f Γ := fun Γ h =>
        renameWorldCedent_congr fun w hw => ite_eq_right_iff.mpr fun hfv =>
          absurd (hfv ▸ mem_worldSymsCedent_renameWorldCedent.mpr ⟨w, hw, rfl⟩) h
      refine ⟨fun x => if f x = f v then u₀ else f x,
        renameWorldRel_congr fun w hw => ite_eq_right_iff.mpr fun hfv =>
          absurd (by simp [S, ← hfv, mem_worldSymsRel_renameWorldRel.mpr ⟨w, hw, rfl⟩]) hmem,
        rC _ (fun h => hmem (by simp [S, worldSymsCedent_add, h])),
        rC _ (fun h => hmem (by simp [S, worldSymsCedent_add, h])),
        rC _ (fun h => hmem (by simp [S, worldSymsCedent_add, h])),
        rC _ (fun h => hmem (by simp [S, worldSymsCedent_add, h])),
        Or.inl (by dsimp only; simp only [↓reduceIte]; exact hu₀)⟩

private theorem rename_cons_mk (f : WorldSym → WorldSym) (v : WorldSym) (A : Formula)
    (Γ : Cedent) : renameWorldCedent f (⟨v, A⟩ ::ₘ Γ) = ⟨f v, A⟩ ::ₘ renameWorldCedent f Γ := by
  rw [renameWorldCedent_cons, LabFormula.renameWorld_mk]

private theorem isPolytreeSeq_rel_left {R : RelCtx} {v w : WorldSym} {A B : Formula}
    {Γ Δ : Cedent} (hw : w ∈ worldSymsRel R) (h : IsPolytreeSeq R (⟨v, A⟩ ::ₘ Γ) Δ) :
    IsPolytreeSeq R (⟨w, B⟩ ::ₘ Γ) Δ :=
  isPolytreeSeq_of_subset h fun _ hz => by
    simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz ⊢
    rcases hz with (h1 | (rfl | h2)) | h3 <;> [tauto; exact Or.inl (Or.inl hw); tauto; tauto]

private theorem labIKt2_tree_like_aux {cut : Bool} {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : LabIKt2 cut R Γ lf) :
    ∀ f : WorldSym → WorldSym,
      IsPolytreeSeq (renameWorldRel f R) (renameWorldCedent f Γ) {lf.renameWorld f} →
      TreeLabIKt2 cut (renameWorldRel f R) (renameWorldCedent f Γ) (lf.renameWorld f) := by
  intro f hpoly
  induction h generalizing f with
  | @id R₀ v A hA =>
    simp only [renameWorldCedent_singleton, LabFormula.renameWorld_mk] at hpoly ⊢
    exact .id hA hpoly
  | @cut R₀ Γ₁ Γ₂ v A lf₀ hc _ _ ih1 ih2 =>
    rw [renameWorldCedent_add] at hpoly ⊢
    rcases exists_cut_witness_map (R := R₀) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ₁ := 0) (Δ₂ := {lf₀}) f v
      with ⟨g, hgR, hg1, hg2, _, hgD, hgv⟩
    simp only [renameWorldCedent_zero, zero_add, renameWorldCedent_singleton] at hgD hgv
    have hgD' : lf₀.renameWorld g = lf₀.renameWorld f := by simpa using hgD
    have hp1 : IsPolytreeSeq (renameWorldRel f R₀) (renameWorldCedent f Γ₁) {⟨g v, A⟩} :=
      isPolytreeSeq_singleton_insert (g v) hpoly hgv
        (by
          rw [worldSymsCedent_add]
          exact Finset.subset_union_left.trans (Finset.subset_insert _ _))
        (by rw [worldSymsCedent_singleton]; exact Finset.singleton_subset_iff.mpr (by simp))
    have hp2 : IsPolytreeSeq (renameWorldRel f R₀) (⟨g v, A⟩ ::ₘ renameWorldCedent f Γ₂)
        {lf₀.renameWorld f} := isPolytreeSeq_singleton_insert (g v) hpoly hgv
      (by rw [worldSymsCedent_cons, worldSymsCedent_add]
          exact Finset.insert_subset_insert _ Finset.subset_union_right) (Finset.subset_insert _ _)
    have d1 := ih1 g (by rw [hgR, hg1, LabFormula.renameWorld_mk]; exact hp1)
    have d2 := ih2 g (by rw [hgR, rename_cons_mk, hg2, hgD']; exact hp2)
    rw [hgR, hg1, LabFormula.renameWorld_mk] at d1; rw [hgR, rename_cons_mk, hg2, hgD'] at d2
    exact .cut hc hpoly d1 d2
  | wkL hA _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    exact .wkL hA hpoly (ih f (isPolytreeSeq_of_subset hpoly fun _ hz => by
      simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz ⊢; tauto))
  | cntrL _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    have d := ih f (by rw [rename_cons_mk, rename_cons_mk]
                       exact isPolytreeSeq_of_subset hpoly (by simp [worldSymsCedent_cons]))
    rw [rename_cons_mk, rename_cons_mk] at d; exact .cntrL hpoly d
  | @impL R₀ Γ₁ Γ₂ v A B lf₀ _ _ ih1 ih2 =>
    rw [rename_cons_mk, renameWorldCedent_add] at hpoly ⊢
    have d1 := ih1 f (by
      rw [LabFormula.renameWorld_mk]
      exact isPolytreeSeq_of_subset hpoly fun _ hz => by
        simp only [Finset.mem_union, worldSymsCedent_cons, worldSymsCedent_add,
          worldSymsCedent_singleton, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
    have d2 := ih2 f (by
      rw [rename_cons_mk]
      exact isPolytreeSeq_of_subset hpoly fun _ hz => by
        simp only [Finset.mem_union, worldSymsCedent_cons, worldSymsCedent_add,
          Finset.mem_insert] at hz ⊢; tauto)
    rw [LabFormula.renameWorld_mk] at d1; rw [rename_cons_mk] at d2; exact .impL hpoly d1 d2
  | @impR R₀ Γ₀ v A B _ ih =>
    rw [LabFormula.renameWorld_mk] at hpoly ⊢
    have d := ih f (by
      rw [rename_cons_mk, LabFormula.renameWorld_mk]
      exact isPolytreeSeq_of_subset hpoly fun _ hz => by
        simp only [Finset.mem_union, worldSymsCedent_cons, worldSymsCedent_singleton,
          Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
    rw [rename_cons_mk, LabFormula.renameWorld_mk] at d; exact .impR hpoly d
  | @allL R₀ Γ₀ v A C lf₀ hA hC _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    have d := ih f (by rw [rename_cons_mk]
                       exact isPolytreeSeq_of_subset hpoly (by simp [worldSymsCedent_cons]))
    rw [rename_cons_mk] at d; exact .allL hA hC hpoly d
  | @allR R₀ Γ₀ v A P hA hPΓ hPA _ ih =>
    rw [LabFormula.renameWorld_mk] at hpoly ⊢
    have d := ih f (by rw [LabFormula.renameWorld_mk]
                       exact isPolytreeSeq_of_subset hpoly (by simp [worldSymsCedent_singleton]))
    rw [LabFormula.renameWorld_mk] at d
    exact .allR hA (by simpa [propSymsCedent_renameWorldCedent] using hPΓ) hPA hpoly d
  | @boxL R₀ Γ₀ v w A lf₀ hr _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    have hr' := renameWorldRel_mem (f := f) hr
    have d := ih f (by
      rw [rename_cons_mk]; exact isPolytreeSeq_rel_left (dst_mem_worldSymsRel hr') hpoly)
    rw [rename_cons_mk] at d; exact .boxL hr' hpoly d
  | @boxR R₀ Γ₀ v w A hwR hwΓ hwv _ ih =>
    rw [LabFormula.renameWorld_mk] at hpoly ⊢
    rcases renameWorld_fresh_step (Δ := 0) f hwR hwΓ
        (by rw [worldSymsCedent_zero]; exact Finset.notMem_empty _) hwv with
      ⟨w', f', hw'R, hw'Γ, _, hw'v, hf'R, _, hf'Γ, _, hf'w⟩
    have d := ih f' (by
      rw [hf'R, hf'Γ, LabFormula.renameWorld_mk, hf'w]
      exact isPolytreeSeq_fresh_edge (a := ⟨f v, w'⟩) (Or.inl rfl) (Δ := 0) (C := A)
        hpoly hw'R hw'v)
    rw [hf'R, hf'Γ, LabFormula.renameWorld_mk, hf'w] at d
    exact .boxR hw'R hw'Γ hw'v hpoly d
  | @bboxL R₀ Γ₀ u v A lf₀ hr _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    have hr' := renameWorldRel_mem (f := f) hr
    have d := ih f (by
      rw [rename_cons_mk]; exact isPolytreeSeq_rel_left (src_mem_worldSymsRel hr') hpoly)
    rw [rename_cons_mk] at d; exact .bboxL hr' hpoly d
  | @bboxR R₀ Γ₀ u v A huR huΓ huv _ ih =>
    rw [LabFormula.renameWorld_mk] at hpoly ⊢
    rcases renameWorld_fresh_step (Δ := 0) f huR huΓ
        (by rw [worldSymsCedent_zero]; exact Finset.notMem_empty _) huv with
      ⟨u', f', hu'R, hu'Γ, _, hu'v, _, hf'R, hf'Γ, _, hf'u⟩
    have d := ih f' (by
      rw [hf'R, hf'Γ, LabFormula.renameWorld_mk, hf'u]
      exact isPolytreeSeq_fresh_edge (a := ⟨u', f v⟩) (Or.inr rfl) (Δ := 0) (C := A)
        hpoly hu'R hu'v)
    rw [hf'R, hf'Γ, LabFormula.renameWorld_mk, hf'u] at d
    exact .bboxR hu'R hu'Γ hu'v hpoly d

/-- Lemma `lem:tree-like` (intuitionistic): any polytree sequent derivable in `LabIKt2` has a
derivation in `TreeLabIKt2` whose every node is a polytree sequent. -/
theorem labIKt2_tree_like {cut : Bool} {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (hpoly : IsPolytreeSeq R Γ {lf}) (h : LabIKt2 cut R Γ lf) : TreeLabIKt2 cut R Γ lf := by
  simpa using labIKt2_tree_like_aux h _root_.id (by simpa using hpoly)

private theorem labKt2_tree_like_aux {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (h : LabKt2 cut R Γ Δ) :
    ∀ f : WorldSym → WorldSym,
      IsPolytreeSeq (renameWorldRel f R) (renameWorldCedent f Γ) (renameWorldCedent f Δ) →
      TreeLabKt2 cut (renameWorldRel f R) (renameWorldCedent f Γ) (renameWorldCedent f Δ) := by
  intro f hpoly
  induction h generalizing f with
  | @id R₀ v A hA =>
    simp only [renameWorldCedent_singleton, LabFormula.renameWorld_mk] at hpoly ⊢
    exact .id hA hpoly
  | @cut R₀ Γ₁ Γ₂ Δ₁ Δ₂ v A hc _ _ ih1 ih2 =>
    simp only [renameWorldCedent_add] at hpoly ⊢
    rcases exists_cut_witness_map (R := R₀) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ₁ := Δ₁) (Δ₂ := Δ₂) f v
      with ⟨g, hgR, hg1, hg2, hd1, hd2, hgv⟩
    have hp1 : IsPolytreeSeq (renameWorldRel f R₀) (renameWorldCedent f Γ₁)
        (⟨g v, A⟩ ::ₘ renameWorldCedent f Δ₁) := isPolytreeSeq_singleton_insert (g v) hpoly hgv
      (by rw [worldSymsCedent_add]; exact Finset.subset_union_left.trans (Finset.subset_insert _ _))
      (by rw [worldSymsCedent_cons, worldSymsCedent_add]
          exact Finset.insert_subset_insert _ Finset.subset_union_left)
    have hp2 : IsPolytreeSeq (renameWorldRel f R₀) (⟨g v, A⟩ ::ₘ renameWorldCedent f Γ₂)
        (renameWorldCedent f Δ₂) := isPolytreeSeq_singleton_insert (g v) hpoly hgv
      (by rw [worldSymsCedent_cons, worldSymsCedent_add]
          exact Finset.insert_subset_insert _ Finset.subset_union_right)
      (by rw [worldSymsCedent_add]
          exact Finset.subset_union_right.trans (Finset.subset_insert _ _))
    have d1 := ih1 g (by rw [hgR, hg1, rename_cons_mk, hd1]; exact hp1)
    have d2 := ih2 g (by rw [hgR, rename_cons_mk, hg2, hd2]; exact hp2)
    rw [hgR, hg1, rename_cons_mk, hd1] at d1; rw [hgR, rename_cons_mk, hg2, hd2] at d2
    exact .cut hc hpoly d1 d2
  | wkL hA _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    exact .wkL hA hpoly (ih f (isPolytreeSeq_of_subset hpoly fun _ hz => by
      simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz ⊢; tauto))
  | wkR hA _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    exact .wkR hA hpoly (ih f (isPolytreeSeq_of_subset hpoly fun _ hz => by
      simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz ⊢; tauto))
  | cntrL _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    have d := ih f (by rw [rename_cons_mk, rename_cons_mk]
                       exact isPolytreeSeq_of_subset hpoly (by simp [worldSymsCedent_cons]))
    rw [rename_cons_mk, rename_cons_mk] at d; exact .cntrL hpoly d
  | cntrR _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    have d := ih f (by rw [rename_cons_mk, rename_cons_mk]
                       exact isPolytreeSeq_of_subset hpoly (by simp [worldSymsCedent_cons]))
    rw [rename_cons_mk, rename_cons_mk] at d; exact .cntrR hpoly d
  | @impL R₀ Γ₁ Γ₂ Δ₁ Δ₂ v A B _ _ ih1 ih2 =>
    rw [rename_cons_mk, renameWorldCedent_add, renameWorldCedent_add] at hpoly ⊢
    have d1 := ih1 f (by
      rw [rename_cons_mk]; exact isPolytreeSeq_of_subset hpoly fun _ hz => by
        simp only [Finset.mem_union, worldSymsCedent_cons, worldSymsCedent_add,
          Finset.mem_insert] at hz ⊢; tauto)
    have d2 := ih2 f (by
      rw [rename_cons_mk]; exact isPolytreeSeq_of_subset hpoly fun _ hz => by
        simp only [Finset.mem_union, worldSymsCedent_cons, worldSymsCedent_add,
          Finset.mem_insert] at hz ⊢; tauto)
    rw [rename_cons_mk] at d1 d2; exact .impL hpoly d1 d2
  | @impR R₀ Γ₀ Δ₀ v A B _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    have d := ih f (by
      rw [rename_cons_mk, rename_cons_mk]; exact isPolytreeSeq_of_subset hpoly fun _ hz => by
        simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz ⊢; tauto)
    rw [rename_cons_mk, rename_cons_mk] at d; exact .impR hpoly d
  | @allL R₀ Γ₀ Δ₀ v A C hA hC _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    have d := ih f (by rw [rename_cons_mk]
                       exact isPolytreeSeq_of_subset hpoly (by simp [worldSymsCedent_cons]))
    rw [rename_cons_mk] at d; exact .allL hA hC hpoly d
  | @allR R₀ Γ₀ Δ₀ v A P hA hPΓ hPΔ hPA _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    have d := ih f (by
      rw [rename_cons_mk]; exact isPolytreeSeq_of_subset hpoly (by simp [worldSymsCedent_cons]))
    rw [rename_cons_mk] at d
    exact .allR hA (by simpa [propSymsCedent_renameWorldCedent] using hPΓ)
      (by simpa [propSymsCedent_renameWorldCedent] using hPΔ) hPA hpoly d
  | @boxL R₀ Γ₀ Δ₀ v w A hr _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    have hr' := renameWorldRel_mem (f := f) hr
    have d := ih f (by
      rw [rename_cons_mk]; exact isPolytreeSeq_rel_left (dst_mem_worldSymsRel hr') hpoly)
    rw [rename_cons_mk] at d; exact .boxL hr' hpoly d
  | @boxR R₀ Γ₀ Δ₀ v w A hwR hwΓ hwΔ hwv _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    rcases renameWorld_fresh_step f hwR hwΓ hwΔ hwv with
      ⟨w', f', hw'R, hw'Γ, hw'Δ, hw'v, hf'R, _, hf'Γ, hf'Δ, hf'w⟩
    have d := ih f' (by
      rw [hf'R, hf'Γ, rename_cons_mk, hf'Δ, hf'w]
      exact isPolytreeSeq_fresh_edge (a := ⟨f v, w'⟩) (Or.inl rfl) (C := A) hpoly hw'R hw'v)
    rw [hf'R, hf'Γ, rename_cons_mk, hf'Δ, hf'w] at d
    exact .boxR hw'R hw'Γ hw'Δ hw'v hpoly d
  | @bboxL R₀ Γ₀ Δ₀ u v A hr _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    have hr' := renameWorldRel_mem (f := f) hr
    have d := ih f (by
      rw [rename_cons_mk]; exact isPolytreeSeq_rel_left (src_mem_worldSymsRel hr') hpoly)
    rw [rename_cons_mk] at d; exact .bboxL hr' hpoly d
  | @bboxR R₀ Γ₀ Δ₀ u v A huR huΓ huΔ huv _ ih =>
    rw [rename_cons_mk] at hpoly ⊢
    rcases renameWorld_fresh_step f huR huΓ huΔ huv with
      ⟨u', f', hu'R, hu'Γ, hu'Δ, hu'v, _, hf'R, hf'Γ, hf'Δ, hf'u⟩
    have d := ih f' (by
      rw [hf'R, hf'Γ, rename_cons_mk, hf'Δ, hf'u]
      exact isPolytreeSeq_fresh_edge (a := ⟨u', f v⟩) (Or.inr rfl) (C := A) hpoly hu'R hu'v)
    rw [hf'R, hf'Γ, rename_cons_mk, hf'Δ, hf'u] at d
    exact .bboxR hu'R hu'Γ hu'Δ hu'v hpoly d

/-- Lemma `lem:tree-like` (classical): any polytree sequent derivable in `LabKt2` has a
derivation in `TreeLabKt2` whose every node is a polytree sequent. -/
theorem labKt2_tree_like {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (hpoly : IsPolytreeSeq R Γ Δ) (h : LabKt2 cut R Γ Δ) : TreeLabKt2 cut R Γ Δ := by
  simpa using labKt2_tree_like_aux h _root_.id (by simpa using hpoly)

end

end Papers.arxiv_2602_06253
