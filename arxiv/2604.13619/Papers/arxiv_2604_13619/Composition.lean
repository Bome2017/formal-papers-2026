module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Compositions of
   $n$-homomorphisms", arXiv:2604.13619 (v1), https://arxiv.org/abs/2604.13619. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.13619/README.md.
-/

public import Papers.arxiv_2604_13619.RecursionSymmetry
public import Mathlib.Order.Partition.Finpartition

/-!
# Composition Formula and Compositions of $n$-Homomorphisms (`arXiv:2604.13619v1`)

Formalizes the set-partition composition formula for $n$-Frobenius maps (`\label{thm.4}`), its
explicit low-degree expansions ($n = 2, 3$), and the main composition theorem for Frobenius
$n$-homomorphisms (`\label{thm.6}`) from Darij Grinberg, *Compositions of $n$-homomorphisms*
(`arXiv:2604.13619v1`, dated 14 April 2026; `nfrobe.tex`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given an associative unital ring $A$ (not assumed commutative), commutative rings $B$ and $C$, and
central $\mathbb{Z}$-linear maps $g : A \to^+ B$ and $f : B \to^+ C$, this module establishes:
- a bijection between pairs $(\omega, o)$ (with $\omega \in \Pi_P$ and
  $o \in \mathrm{Option}\,\omega$) and set partitions $\Pi_{P \cup \{x\}}$ for $x \notin P$,
  decomposing partitions by deleting $x$;
- the composition formula expressing $(f \circ g)_P(a)$ as the sum over all set partitions
  $\pi \in \Pi_P$ of $f_\pi(Q \mapsto g_Q(a))$ (`frobeniusMapFinset_comp`, `frobeniusMapOn_comp`,
  `frobeniusMap_comp`);
- the explicit $2$-term and $5$-term expansions for $n = 2$ and $n = 3$
  (`frobeniusMap_comp_two`, `frobeniusMap_comp_three`);
- the composition theorem that if $f : B \to^+ C$ is an $n$-homomorphism and $g : A \to^+ B$ is an
  $m$-homomorphism, then $f \circ g : A \to^+ C$ is an $(nm)$-homomorphism
  (`IsFrobeniusHom.comp`).

## Main declarations

- `Papers.«arxiv-2604.13619».frobeniusMapFinset_comp`,
  `Papers.«arxiv-2604.13619».frobeniusMapOn_comp`,
  `Papers.«arxiv-2604.13619».frobeniusMap_comp`: Theorem `\label{thm.4}` (composition formula for
  $n$-Frobenius maps over finite subsets, finite types, and `Fin n`).
- `Papers.«arxiv-2604.13619».frobeniusMap_comp_two`,
  `Papers.«arxiv-2604.13619».frobeniusMap_comp_three`: explicit low-degree composition expansions
  for $n = 2$ and $n = 3$.
- `Papers.«arxiv-2604.13619».IsFrobeniusHom.comp`: Theorem `\label{thm.6}` (composition of an
  $n$-homomorphism with an $m$-homomorphism is an $(nm)$-homomorphism).

## Source correspondence

All references are to `nfrobe.tex`:
- `\label{thm.4}` and `\label{eq.darij2.t4.bP}` (lines 1213–1236, proof lines 1261–1642):
  `frobeniusMapFinset_comp`, `frobeniusMapOn_comp`, `frobeniusMap_comp`.
- Low-degree composition `Example` (lines 1238–1259): `frobeniusMap_comp_two`,
  `frobeniusMap_comp_three`.
- `\label{thm.6}` (lines 361–366, proof lines 1646–1736): `IsFrobeniusHom.comp`.
-/

public section

namespace Papers.arxiv_2604_13619

section PartitionInsert

variable {α : Type*} [DecidableEq α] {P : Finset α} {x : α}

private def delPartition (hx : x ∉ P) (π : Finpartition (insert x P)) : Finpartition P :=
  (π.avoid {x}).copy (by simp [Finset.sdiff_singleton_eq_erase, hx])

private lemma mem_delPartition_parts (hx : x ∉ P) (π : Finpartition (insert x P)) (Q : Finset α) :
    Q ∈ (delPartition hx π).parts ↔ ∃ R ∈ π.parts, ¬R ⊆ {x} ∧ R \ {x} = Q := by
  simp [delPartition, Finpartition.copy]

private def addSingletonPartition (hx : x ∉ P) (ω : Finpartition P) :
    Finpartition (insert x P) :=
  ω.extend (Finset.singleton_ne_empty x) (Finset.disjoint_singleton_right.mpr hx) (by simp)

private lemma addSingletonPartition_parts (hx : x ∉ P) (ω : Finpartition P) :
    (addSingletonPartition hx ω).parts = insert {x} ω.parts :=
  rfl

private def insertBlockPartition (hx : x ∉ P) (ω : Finpartition P) (Q : Finset α)
    (hQ : Q ∈ ω.parts) : Finpartition (insert x P) :=
  Finpartition.ofExistsUnique (insert (insert x Q) (ω.parts.erase Q))
    (fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact Finset.insert_subset_insert x (ω.subset hQ)
      · exact (ω.subset (Finset.mem_erase.mp hp').2).trans (Finset.subset_insert x P))
    (fun a ha ↦ by
      by_cases hax : a = x
      · subst hax
        refine ⟨insert a Q, ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, ?_⟩
        rintro t ⟨ht, hat⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rfl
        · exact absurd (ω.subset (Finset.mem_erase.mp ht').2 hat) hx
      · have haP : a ∈ P := (Finset.mem_insert.mp ha).resolve_left hax
        by_cases haQ : a ∈ Q
        · refine ⟨insert x Q, ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem haQ⟩, ?_⟩
          rintro t ⟨ht, hat⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rfl
          · exact absurd (ω.eq_of_mem_parts (Finset.mem_erase.mp ht').2 hQ hat haQ)
              (Finset.mem_erase.mp ht').1
        · obtain ⟨t, ⟨ht, hat⟩, huniq⟩ := ω.existsUnique_mem haP
          have htQ : t ≠ Q := fun h ↦ haQ (h ▸ hat)
          refine ⟨t, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨htQ, ht⟩), hat⟩, ?_⟩
          rintro u ⟨hu, hau⟩
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact absurd ((Finset.mem_insert.mp hau).resolve_left hax) haQ
          · exact huniq u ⟨(Finset.mem_erase.mp hu').2, hau⟩)
    (fun h ↦ by
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact Finset.insert_ne_empty x Q h1.symm
      · exact ω.empty_notMem_parts (Finset.mem_erase.mp h2).2)

private lemma insertBlockPartition_parts (hx : x ∉ P) (ω : Finpartition P) (Q : Finset α)
    (hQ : Q ∈ ω.parts) :
    (insertBlockPartition hx ω Q hQ).parts = insert (insert x Q) (ω.parts.erase Q) :=
  rfl

private lemma notMem_of_mem_parts (hx : x ∉ P) {ω : Finpartition P} {R : Finset α}
    (hR : R ∈ ω.parts) : x ∉ R :=
  fun hxR ↦ hx (ω.subset hR hxR)

omit [DecidableEq α] in
private lemma not_subset_singleton_of_notMem {R : Finset α} (hRne : R.Nonempty) (hxR : x ∉ R) :
    ¬R ⊆ {x} := by
  intro hsub
  obtain ⟨y, hy⟩ := hRne
  have hyx : y = x := Finset.mem_singleton.mp (hsub hy)
  exact hxR (hyx ▸ hy)

private lemma delPartition_addSingleton (hx : x ∉ P) (ω : Finpartition P) :
    delPartition hx (addSingletonPartition hx ω) = ω := by
  ext Q
  rw [mem_delPartition_parts, addSingletonPartition_parts]
  refine ⟨?_, ?_⟩
  · rintro ⟨R, hR, hRnot, rfl⟩
    rcases Finset.mem_insert.mp hR with rfl | hRω
    · exact absurd Finset.Subset.rfl hRnot
    · have hxR : x ∉ R := notMem_of_mem_parts hx hRω
      simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hxR] using hRω
  · intro hQ
    have hxQ : x ∉ Q := notMem_of_mem_parts hx hQ
    refine ⟨Q, Finset.mem_insert_of_mem hQ,
      not_subset_singleton_of_notMem (ω.nonempty_of_mem_parts hQ) hxQ, ?_⟩
    simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hxQ]

private lemma delPartition_insertBlock (hx : x ∉ P) (ω : Finpartition P) (Q : Finset α)
    (hQ : Q ∈ ω.parts) :
    delPartition hx (insertBlockPartition hx ω Q hQ) = ω := by
  have hxQ : x ∉ Q := notMem_of_mem_parts hx hQ
  ext S
  rw [mem_delPartition_parts, insertBlockPartition_parts]
  refine ⟨?_, ?_⟩
  · rintro ⟨R, hR, _, rfl⟩
    rcases Finset.mem_insert.mp hR with rfl | hR'
    · simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hxQ] using hQ
    · have hRω : R ∈ ω.parts := (Finset.mem_erase.mp hR').2
      have hxR : x ∉ R := notMem_of_mem_parts hx hRω
      simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hxR] using hRω
  · intro hS
    by_cases hSQ : S = Q
    · subst hSQ
      obtain ⟨y, hyS⟩ := ω.nonempty_of_mem_parts hS
      have hnot : ¬insert x S ⊆ {x} := fun hsub ↦
        hxQ ((Finset.mem_singleton.mp (hsub (Finset.mem_insert_of_mem hyS))) ▸ hyS)
      refine ⟨insert x S, Finset.mem_insert_self _ _, hnot, ?_⟩
      simp [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hxQ]
    · have hxS : x ∉ S := notMem_of_mem_parts hx hS
      refine ⟨S, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hSQ, hS⟩),
        not_subset_singleton_of_notMem (ω.nonempty_of_mem_parts hS) hxS, ?_⟩
      simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hxS]

private lemma part_x_mem_parts (π : Finpartition (insert x P)) : π.part x ∈ π.parts :=
  π.part_mem.mpr (Finset.mem_insert_self x P)

private lemma x_mem_part_x (π : Finpartition (insert x P)) : x ∈ π.part x :=
  π.mem_part (Finset.mem_insert_self x P)

private lemma notMem_of_ne_part_x {π : Finpartition (insert x P)} {R : Finset α}
    (hR : R ∈ π.parts) (hRne : R ≠ π.part x) : x ∉ R :=
  fun hxR ↦ hRne (π.part_eq_of_mem hR hxR).symm

private lemma part_x_not_subset_singleton {π : Finpartition (insert x P)} (h : π.part x ≠ {x}) :
    ¬π.part x ⊆ {x} := fun hsub ↦
  h (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (x_mem_part_x π)))

private lemma sigma_option_none_eq {ω₁ ω₂ : Finpartition P} (h : ω₁ = ω₂) :
    (⟨ω₁, none⟩ : Σ ω : Finpartition P, Option ω.parts) = ⟨ω₂, none⟩ := by
  subst h
  rfl

private lemma sigma_option_some_eq {ω₁ ω₂ : Finpartition P} {Q₁ : ω₁.parts} {Q₂ : ω₂.parts}
    (hω : ω₁ = ω₂) (hQ : Q₁.1 = Q₂.1) :
    (⟨ω₁, some Q₁⟩ : Σ ω : Finpartition P, Option ω.parts) = ⟨ω₂, some Q₂⟩ := by
  subst hω
  exact congrArg (fun q ↦ (⟨ω₁, some q⟩ : Σ ω : Finpartition P, Option ω.parts)) (Subtype.ext hQ)

private def finpartitionInsertEquiv (hx : x ∉ P) :
    (Σ ω : Finpartition P, Option ω.parts) ≃ Finpartition (insert x P) where
  toFun
    | ⟨ω, none⟩ => addSingletonPartition hx ω
    | ⟨ω, some Q⟩ => insertBlockPartition hx ω Q.1 Q.2
  invFun π :=
    if h : π.part x = {x} then
      ⟨delPartition hx π, none⟩
    else
      ⟨delPartition hx π, some ⟨π.part x \ {x},
        (mem_delPartition_parts hx π _).mpr
          ⟨π.part x, part_x_mem_parts π, part_x_not_subset_singleton h, rfl⟩⟩⟩
  left_inv p := by
    rcases p with ⟨ω, o⟩
    rcases o with _ | ⟨Q, hQ⟩
    · have hpart : (addSingletonPartition hx ω).part x = {x} :=
        (addSingletonPartition hx ω).part_eq_of_mem
          (by rw [addSingletonPartition_parts]; exact Finset.mem_insert_self _ _)
          (Finset.mem_singleton_self x)
      dsimp only
      split_ifs
      exact sigma_option_none_eq (delPartition_addSingleton hx ω)
    · have hpart : (insertBlockPartition hx ω Q hQ).part x = insert x Q :=
        (insertBlockPartition hx ω Q hQ).part_eq_of_mem
          (by rw [insertBlockPartition_parts]; exact Finset.mem_insert_self _ _)
          (Finset.mem_insert_self x Q)
      have hxQ : x ∉ Q := notMem_of_mem_parts hx hQ
      have hne : insert x Q ≠ {x} := by
        obtain ⟨y, hyQ⟩ := ω.nonempty_of_mem_parts hQ
        intro heq
        have hyx : y = x := Finset.mem_singleton.mp (heq ▸ Finset.mem_insert_of_mem hyQ)
        exact hxQ (hyx ▸ hyQ)
      have hsdiff : insert x Q \ {x} = Q := by
        simp [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hxQ]
      dsimp only
      split_ifs with h
      · exact absurd (hpart.symm.trans h) hne
      · refine sigma_option_some_eq (delPartition_insertBlock hx ω Q hQ) ?_
        dsimp only
        rw [hpart, hsdiff]
  right_inv π := by
    dsimp only
    split_ifs with h
    · ext S
      rw [addSingletonPartition_parts, Finset.mem_insert, mem_delPartition_parts]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨R, hR, hRnot, rfl⟩)
        · exact h ▸ part_x_mem_parts π
        · have hRne : R ≠ π.part x := fun hEq ↦ hRnot (by simp [hEq, h])
          have hxR : x ∉ R := notMem_of_ne_part_x hR hRne
          simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hxR] using hR
      · intro hS
        by_cases hSx : S = {x}
        · exact Or.inl hSx
        · right
          have hSne : S ≠ π.part x := h ▸ hSx
          have hxS : x ∉ S := notMem_of_ne_part_x hS hSne
          refine ⟨S, hS, not_subset_singleton_of_notMem (π.nonempty_of_mem_parts hS) hxS, ?_⟩
          simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hxS]
    · set R := π.part x
      set Q := R \ {x}
      have hRmem : R ∈ π.parts := part_x_mem_parts π
      have hxR : x ∈ R := x_mem_part_x π
      have hins : insert x Q = R := by
        ext y
        simp only [Q, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        by_cases hy : y = x
        · subst hy
          simp [hxR]
        · simp [hy]
      have hQne : Q.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hQemp
        exact part_x_not_subset_singleton h (Finset.sdiff_eq_empty_iff_subset.mp hQemp)
      ext S
      rw [insertBlockPartition_parts, Finset.mem_insert, Finset.mem_erase]
      dsimp only
      rw [mem_delPartition_parts, hins]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨hSQ, T, hT, hTnot, rfl⟩)
        · exact hRmem
        · have hTR : T ≠ R := fun hEq ↦ hSQ (hEq ▸ rfl)
          have hxT : x ∉ T := notMem_of_ne_part_x hT hTR
          simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hxT] using hT
      · intro hS
        by_cases hSR : S = R
        · exact Or.inl hSR
        · right
          have hxS : x ∉ S := notMem_of_ne_part_x hS hSR
          have hSQ : S ≠ Q := by
            intro hEq
            obtain ⟨y, hyQ⟩ := hQne
            have hyS : y ∈ S := hEq ▸ hyQ
            have hyR : y ∈ R := (Finset.mem_sdiff.mp hyQ).1
            exact hSR (π.eq_of_mem_parts hS hRmem hyS hyR)
          refine ⟨hSQ, S, hS, not_subset_singleton_of_notMem (π.nonempty_of_mem_parts hS) hxS, ?_⟩
          simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hxS]

end PartitionInsert

section CompositionFormula

variable {A B C : Type*} [Ring A] [CommRing B] [CommRing C]

private lemma frobeniusMapFinset_insertBlock (f : B →+ C) (hf : IsCentral f)
    {α : Type*} [DecidableEq α] {P : Finset α} {x : α} (hx : x ∉ P)
    (ω : Finpartition P) (Q : Finset α) (hQ : Q ∈ ω.parts) (b : Finset α → B) :
    frobeniusMapFinset f hf (insertBlockPartition hx ω Q hQ).parts b =
      frobeniusMapFinset f hf ω.parts (Function.update b Q (b (insert x Q))) := by
  have hnot : ∀ R ∈ ω.parts, R ≠ insert x Q := fun R hR hEq ↦
    notMem_of_mem_parts hx hR (hEq ▸ Finset.mem_insert_self x Q)
  let e : ↥ω.parts ≃ ↥(insert (insert x Q) (ω.parts.erase Q)) :=
    { toFun := fun R ↦
        if hR : R.1 = Q then ⟨insert x Q, Finset.mem_insert_self _ _⟩
        else ⟨R.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hR, R.2⟩)⟩
      invFun := fun S ↦
        if hS : S.1 = insert x Q then ⟨Q, hQ⟩
        else ⟨S.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp S.2).resolve_left hS)).2⟩
      left_inv := fun R ↦ by
        by_cases hR : R.1 = Q
        · ext
          simp [hR]
        · have hRne : R.1 ≠ insert x Q := hnot R.1 R.2
          ext
          simp [hR, hRne]
      right_inv := fun S ↦ by
        by_cases hS : S.1 = insert x Q
        · ext
          simp [hS]
        · have hS' : S.1 ∈ ω.parts.erase Q := (Finset.mem_insert.mp S.2).resolve_left hS
          have hSQ : S.1 ≠ Q := (Finset.mem_erase.mp hS').1
          ext
          simp [hS, hSQ] }
  rw [insertBlockPartition_parts, frobeniusMapFinset_apply, frobeniusMapFinset_apply,
    ← frobeniusMapOn_equiv f hf e (fun S : ↥(insert (insert x Q) (ω.parts.erase Q)) ↦ b S.1)]
  refine frobeniusMapOn_congr f hf fun R ↦ ?_
  by_cases hR : R.1 = Q
  · simp [e, hR]
  · simp [e, hR]

private lemma frobeniusMapFinset_comp_fiber (f : B →+ C) (g : A →+ B) (hf : IsCentral f)
    (hg : IsCentral g) {α : Type*} [DecidableEq α] {P : Finset α} {x : α} (hx : x ∉ P)
    (ω : Finpartition P) (a : α → A) :
    let b : Finset α → B := fun Q ↦ frobeniusMapFinset g hg Q a
    frobeniusMapFinset f hf (addSingletonPartition hx ω).parts b +
        ∑ Q : ω.parts, frobeniusMapFinset f hf (insertBlockPartition hx ω Q.1 Q.2).parts b =
      (f.comp g) (a x) * frobeniusMapFinset f hf ω.parts b -
        ∑ i ∈ P, frobeniusMapFinset f hf ω.parts
          (fun R ↦ frobeniusMapFinset g hg R (Function.update a i (a i * a x))) := by
  intro b
  have hsing_notMem : ({x} : Finset α) ∉ ω.parts := fun h ↦
    notMem_of_mem_parts hx h (Finset.mem_singleton_self x)
  have hbx : b {x} = g (a x) := frobeniusMapFinset_singleton g hg x a
  have hadd : frobeniusMapFinset f hf (addSingletonPartition hx ω).parts b =
      (f.comp g) (a x) * frobeniusMapFinset f hf ω.parts b -
        ∑ Q ∈ ω.parts, frobeniusMapFinset f hf ω.parts (Function.update b Q (b Q * b {x})) := by
    rw [addSingletonPartition_parts, frobeniusMapFinset_insert f hf hsing_notMem b]
    simp [hbx]
  have hins_each : ∀ Q : ω.parts,
      frobeniusMapFinset f hf (insertBlockPartition hx ω Q.1 Q.2).parts b =
        frobeniusMapFinset f hf ω.parts (Function.update b Q.1 (b Q.1 * b {x})) -
          ∑ i ∈ Q.1, frobeniusMapFinset f hf ω.parts
            (fun R ↦ frobeniusMapFinset g hg R (Function.update a i (a i * a x))) := fun Q ↦ by
    have hxQ : x ∉ Q.1 := notMem_of_mem_parts hx Q.2
    have hb_ins : b (insert x Q.1) =
        b Q.1 * b {x} -
          ∑ i ∈ Q.1, frobeniusMapFinset g hg Q.1 (Function.update a i (a i * a x)) := by
      simp only [b, hbx]
      rw [frobeniusMapFinset_insert g hg hxQ a, mul_comm]
    rw [frobeniusMapFinset_insertBlock f hf hx ω Q.1 Q.2 b, hb_ins,
      frobeniusMapFinset_update_sub f hf Q.2, frobeniusMapFinset_update_sum f hf Q.2]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ frobeniusMapFinset_congr f hf fun R hR ↦ ?_
    by_cases hRQ : R = Q.1
    · subst hRQ
      simp
    · rw [Function.update_of_ne hRQ]
      refine frobeniusMapFinset_congr g hg fun y hy ↦ ?_
      have hyi : y ≠ i := fun hEq ↦ hRQ (ω.eq_of_mem_parts hR Q.2 (hEq ▸ hy) hi)
      simp [hyi]
  have hins_sum :
      ∑ Q : ω.parts, frobeniusMapFinset f hf (insertBlockPartition hx ω Q.1 Q.2).parts b =
        (∑ Q ∈ ω.parts, frobeniusMapFinset f hf ω.parts (Function.update b Q (b Q * b {x}))) -
          ∑ i ∈ P, frobeniusMapFinset f hf ω.parts
            (fun R ↦ frobeniusMapFinset g hg R (Function.update a i (a i * a x))) := by
    rw [Finset.sum_congr rfl fun Q _ ↦ hins_each Q, Finset.sum_sub_distrib]
    have h1 : ∑ Q : ω.parts,
        frobeniusMapFinset f hf ω.parts (Function.update b Q.1 (b Q.1 * b {x})) =
        ∑ Q ∈ ω.parts, frobeniusMapFinset f hf ω.parts (Function.update b Q (b Q * b {x})) := by
      rw [← Finset.sum_attach ω.parts]
      rfl
    have h2 : ∑ Q : ω.parts, ∑ i ∈ Q.1, frobeniusMapFinset f hf ω.parts
          (fun R ↦ frobeniusMapFinset g hg R (Function.update a i (a i * a x))) =
        ∑ i ∈ P, frobeniusMapFinset f hf ω.parts
          (fun R ↦ frobeniusMapFinset g hg R (Function.update a i (a i * a x))) := by
      have hattach : ∑ Q : ω.parts, ∑ i ∈ Q.1, frobeniusMapFinset f hf ω.parts
            (fun R ↦ frobeniusMapFinset g hg R (Function.update a i (a i * a x))) =
          ∑ Q ∈ ω.parts, ∑ i ∈ Q, frobeniusMapFinset f hf ω.parts
            (fun R ↦ frobeniusMapFinset g hg R (Function.update a i (a i * a x))) := by
        rw [← Finset.sum_attach ω.parts]
        rfl
      rw [hattach,
        ← Finset.sum_biUnion (t := fun Q ↦ Q) (fun Q hQ R hR hQR ↦ ω.disjoint hQ hR hQR)]
      rw [show ω.parts.biUnion (fun Q ↦ Q) = P from ω.biUnion_parts]
    rw [h1, h2]
  rw [hadd, hins_sum, sub_add_sub_cancel]

/-- Composition formula for finite-subset Frobenius maps: for central $\mathbb{Z}$-linear maps
`g : A →+ B` and `f : B →+ C` (with `B` and `C` commutative), the Frobenius map of `f.comp g`
indexed by `P : Finset α` equals the sum over all set partitions `π` of `P` of the Frobenius map of
`f` evaluated on the block values `Q ↦ frobeniusMapFinset g hg Q a`. -/
theorem frobeniusMapFinset_comp (f : B →+ C) (g : A →+ B) (hf : IsCentral f) (hg : IsCentral g)
    {α : Type*} [DecidableEq α] (P : Finset α) (a : α → A) :
    frobeniusMapFinset (f.comp g) (hg.comp f) P a =
      ∑ π : Finpartition P,
        frobeniusMapFinset f hf π.parts (fun Q ↦ frobeniusMapFinset g hg Q a) := by
  induction P using Finset.induction_on generalizing a with
  | empty =>
    rw [frobeniusMapFinset_empty, ← Finset.bot_eq_empty, Fintype.sum_unique]
    have hempty : (default : Finpartition (⊥ : Finset α)).parts = ∅ := by
      ext Q
      simp only [Finset.notMem_empty, iff_false]
      intro hQ
      exact (default : Finpartition (⊥ : Finset α)).ne_empty hQ
        (Finset.subset_empty.mp ((default : Finpartition (⊥ : Finset α)).subset hQ))
    rw [hempty, frobeniusMapFinset_empty]
  | insert x P hx ih =>
    set b : Finset α → B := fun Q ↦ frobeniusMapFinset g hg Q a
    have hsplit : ∑ π : Finpartition (insert x P), frobeniusMapFinset f hf π.parts b =
        ∑ ω : Finpartition P,
          (frobeniusMapFinset f hf (addSingletonPartition hx ω).parts b +
            ∑ Q : ω.parts,
              frobeniusMapFinset f hf (insertBlockPartition hx ω Q.1 Q.2).parts b) := by
      rw [← Fintype.sum_equiv (finpartitionInsertEquiv hx) _ _ (fun _ ↦ rfl),
        Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Fintype.sum_option]
      rfl
    rw [hsplit, Finset.sum_congr rfl fun ω _ ↦ frobeniusMapFinset_comp_fiber f g hf hg hx ω a,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm, ← ih a]
    have hih_upd : ∑ i ∈ P, ∑ ω : Finpartition P, frobeniusMapFinset f hf ω.parts
          (fun R ↦ frobeniusMapFinset g hg R (Function.update a i (a i * a x))) =
        ∑ i ∈ P, frobeniusMapFinset (f.comp g) (hg.comp f) P (Function.update a i (a i * a x)) :=
      Finset.sum_congr rfl fun i _ ↦ (ih (Function.update a i (a i * a x))).symm
    rw [hih_upd, ← frobeniusMapFinset_insert (f.comp g) (hg.comp f) hx a]

/-- Composition formula for `frobeniusMapOn` indexed by an arbitrary finite type `α`. -/
theorem frobeniusMapOn_comp (f : B →+ C) (g : A →+ B) (hf : IsCentral f) (hg : IsCentral g)
    {α : Type*} [Fintype α] [DecidableEq α] (a : α → A) :
    frobeniusMapOn (f.comp g) (hg.comp f) a =
      ∑ π : Finpartition (Finset.univ : Finset α),
        frobeniusMapFinset f hf π.parts (fun Q ↦ frobeniusMapFinset g hg Q a) := by
  rw [← frobeniusMapFinset_eq_frobeniusMapOn_univ]
  exact frobeniusMapFinset_comp f g hf hg Finset.univ a

/-- Composition formula for the $n$-Frobenius map of `f.comp g` on `Fin n`:
$(f \circ g)_n(a_0, \dots, a_{n-1}) = \sum_{\pi \in \Pi_{[n]}} f_\pi(Q \mapsto g_Q(a))$. -/
theorem frobeniusMap_comp (f : B →+ C) (g : A →+ B) (hf : IsCentral f) (hg : IsCentral g)
    (n : ℕ) (a : Fin n → A) :
    frobeniusMap (f.comp g) (hg.comp f) n a =
      ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
        frobeniusMapFinset f hf π.parts (fun Q ↦ frobeniusMapFinset g hg Q a) := by
  rw [frobeniusMap_eq_frobeniusMapOn]
  exact frobeniusMapOn_comp f g hf hg a

end CompositionFormula

section LowDegreeComposition

variable {A B C : Type*} [Ring A] [CommRing B] [CommRing C]

/-- Explicit $2$-partition composition expansion for the $2$-Frobenius map:
$(f \circ g)_2(a_0, a_1) = f_1(g_2(a_0, a_1)) + f_2(g(a_0), g(a_1))$. -/
theorem frobeniusMap_comp_two (f : B →+ C) (g : A →+ B) (hf : IsCentral f) (hg : IsCentral g)
    (a : Fin 2 → A) :
    frobeniusMap (f.comp g) (hg.comp f) 2 a =
      frobeniusMap f hf 1 ![frobeniusMap g hg 2 a] +
        frobeniusMap f hf 2 ![g (a 0), g (a 1)] := by
  rw [frobeniusMap_two, frobeniusMap_one, frobeniusMap_two, frobeniusMap_two]
  simp only [AddMonoidHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub]
  ring

/-- Explicit $5$-partition composition expansion for the $3$-Frobenius map:
$(f \circ g)_3(a_0, a_1, a_2) = f_1(g_3(a_0, a_1, a_2)) + f_2(g_2(a_0, a_1), g_1(a_2)) +
f_2(g_2(a_0, a_2), g_1(a_1)) + f_2(g_2(a_1, a_2), g_1(a_0)) +
f_3(g_1(a_0), g_1(a_1), g_1(a_2))$. -/
theorem frobeniusMap_comp_three (f : B →+ C) (g : A →+ B) (hf : IsCentral f) (hg : IsCentral g)
    (a : Fin 3 → A) :
    frobeniusMap (f.comp g) (hg.comp f) 3 a =
      frobeniusMap f hf 1 ![frobeniusMap g hg 3 a] +
        frobeniusMap f hf 2 ![frobeniusMap g hg 2 ![a 0, a 1], frobeniusMap g hg 1 ![a 2]] +
        frobeniusMap f hf 2 ![frobeniusMap g hg 2 ![a 0, a 2], frobeniusMap g hg 1 ![a 1]] +
        frobeniusMap f hf 2 ![frobeniusMap g hg 2 ![a 1, a 2], frobeniusMap g hg 1 ![a 0]] +
        frobeniusMap f hf 3 ![frobeniusMap g hg 1 ![a 0], frobeniusMap g hg 1 ![a 1],
          frobeniusMap g hg 1 ![a 2]] := by
  rw [frobeniusMap_three, frobeniusMap_one, frobeniusMap_three, frobeniusMap_two, frobeniusMap_two,
    frobeniusMap_two, frobeniusMap_two, frobeniusMap_two, frobeniusMap_two, frobeniusMap_three]
  simp only [frobeniusMap_one, AddMonoidHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_mul, map_add, map_sub]
  have h1 : g (a 0) * g (a 2) * g (a 1) = g (a 0) * g (a 1) * g (a 2) := by ring
  have h2 : g (a 1) * g (a 2) * g (a 0) = g (a 0) * g (a 1) * g (a 2) := by ring
  have h3 : g (a 0 * a 1) * g (a 2) = g (a 2) * g (a 0 * a 1) := mul_comm _ _
  have h4 : g (a 0 * a 2) * g (a 1) = g (a 1) * g (a 0 * a 2) := mul_comm _ _
  have h5 : g (a 1 * a 2) * g (a 0) = g (a 0) * g (a 1 * a 2) := mul_comm _ _
  rw [h1, h2, h3, h4, h5]
  ring

end LowDegreeComposition

section CompositionTheorem

variable {A B C : Type*} [Ring A] [CommRing B] [CommRing C]

/-- The composition of a Frobenius $n$-homomorphism `f : B →+ C` with a Frobenius $m$-homomorphism
`g : A →+ B` (where `B` and `C` are commutative rings) is a Frobenius $(n \cdot m)$-homomorphism.
-/
theorem IsFrobeniusHom.comp {f : B →+ C} {g : A →+ B} {n m : ℕ}
    (hf : IsFrobeniusHom f n) (hg : IsFrobeniusHom g m) :
    IsFrobeniusHom (f.comp g) (n * m) := by
  refine isFrobeniusHom_of_isCentral (hg.isCentral.comp f) fun a ↦ ?_
  rw [frobeniusMap_comp f g hf.isCentral hg.isCentral (n * m + 1) a]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  by_cases hcard : n + 1 ≤ π.parts.card
  · exact frobeniusMapFinset_eq_zero_of_le f hf.isCentral hf.frobeniusMap_succ_eq_zero hcard _
  · have hle : π.parts.card ≤ n := Nat.lt_succ_iff.mp (Nat.not_le.mp hcard)
    have hsum : ∑ Q ∈ π.parts, Q.card = n * m + 1 := by
      have hbi := Finset.card_biUnion (s := π.parts) (t := fun Q ↦ Q)
        (fun Q hQ R hR hQR ↦ π.disjoint hQ hR hQR)
      have hbi_eq : π.parts.biUnion (fun Q ↦ Q) = Finset.univ := π.biUnion_parts
      rw [hbi_eq, Finset.card_univ, Fintype.card_fin] at hbi
      exact hbi.symm
    have hex : ∃ Q ∈ π.parts, m + 1 ≤ Q.card := by
      by_contra hnot
      push Not at hnot
      have hbound : ∑ Q ∈ π.parts, Q.card ≤ π.parts.card * m := by
        simpa [smul_eq_mul] using
          Finset.sum_le_card_nsmul π.parts Finset.card m fun Q hQ ↦
            Nat.lt_succ_iff.mp (hnot Q hQ)
      have hnm : π.parts.card * m ≤ n * m := Nat.mul_le_mul_right m hle
      omega
    obtain ⟨Q, hQ, hmQ⟩ := hex
    have hgQ : frobeniusMapFinset g hg.isCentral Q a = 0 :=
      frobeniusMapFinset_eq_zero_of_le g hg.isCentral hg.frobeniusMap_succ_eq_zero hmQ a
    exact frobeniusMapFinset_eq_zero_of_exists_zero f hf.isCentral hQ hgQ

end CompositionTheorem

end Papers.arxiv_2604_13619
