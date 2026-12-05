module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Lukas Neumann, Ander Biguri,
   Gyeongha Hwang, Markus Haltmeier, Johannes Schwab, "Design Choices in Splitting-Based
   Self-Supervised Sparse-View CT Reconstruction", arXiv:2607.10898 (v1),
   https://arxiv.org/abs/2607.10898v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2607_10898.Inference

/-!
# Geometric Splitting Strategies and Multi-Partition Invariance

This module formalizes the geometric sinogram splitting strategies from Section II-E and the
multi-partition invariance theorem (Proposition II.1) from Section II-F of
Gruber et al., *Design Choices in Splitting-Based Self-Supervised Sparse-View CT Reconstruction*
(`arXiv:2607.10898v1`). All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_10898.latticePart` and `Papers.arxiv_2607_10898.latticePartition`:
  regular $d \times d$ lattice splitting $\mathcal{P}_{\mathrm{lat}}^d$ into $s = d^2$ modulo-$d$
  patch residue classes.
* `Papers.arxiv_2607_10898.angularPart`, `Papers.arxiv_2607_10898.angularSplitPartition`,
  and `Papers.arxiv_2607_10898.angularPartition`: regular angular splitting
  $\mathcal{P}_{\mathrm{ang}}^s$ and $\mathcal{P}_{\mathrm{ang}}^d$ ($s = d^2$).
* `Papers.arxiv_2607_10898.detectorPart` and `Papers.arxiv_2607_10898.detectorSplitPartition`:
  regular detector-column splitting $\mathcal{P}_{\mathrm{det}}^s$.
* `Papers.arxiv_2607_10898.IsIrregularLatticePartition` and
  `Papers.arxiv_2607_10898.IsIrregularAngularPartition`: irregular patch-wise and angle-block
  splitting schemes (`manuscript.tex:294-296,309-311`).
* `Papers.arxiv_2607_10898.multiPartitionLoss` and
  `Papers.arxiv_2607_10898.jointAngularDetectorLoss`: multi-partition self-supervised losses
  $\mathcal{L}^Y$ and $\mathcal{L}_{\mathrm{mult}}^d$.
* `Papers.arxiv_2607_10898.intersectionFinpartition` and
  `Papers.arxiv_2607_10898.isPartitionInvariant_multiPartitionAssembledMap`: Proposition II.1
  (`manuscript.tex:351-384`, proof `supplement.tex:4-21`), establishing that the multi-partition
  assembled mapping $\hat{f}^{\mathcal{P}}_{\theta^*} = \frac{1}{K} \sum_{k=1}^K
  f^{\mathcal{P}_k}_{\theta^*}$ is invariant with respect to the intersection partition
  $\tilde{\mathcal{P}} = \bigwedge_{k=1}^K \mathcal{P}_k$.
* `Papers.arxiv_2607_10898.angularSplitPartition_inf_detectorSplitPartition_eq_latticePartition`:
  specialization of Proposition II.1 (`manuscript.tex:400`) showing that intersecting the
  $s$-split angular and $s$-split detector partitions recovers the regular lattice partition
  $\mathcal{P}_{\mathrm{lat}}^s$.

## Source correspondence

* `manuscript.tex:269-312`: single-partition regular and irregular lattice
  and angular splitting schemes.
* `manuscript.tex:313-346`: proposed Multi-Partition Splitting (MPS) and joint angular-detector
  loss $\mathcal{L}_{\mathrm{mult}}^d$.
* `manuscript.tex:351-401` and `supplement.tex:4-21`: Proposition II.1
  (Invariance for multiple partitions) and the $K = 2$ angular-detector intersection identity.

## Formalization Notes

* In `manuscript.tex:324`, the primary angular component of joint angular-detector splitting is
  written $\Omega_{\mathrm{ang}}^j = [m] \times \{\nu \in [m] \mid \nu \bmod s = j\}$ instead of
  $\{\nu \in [m] \mid \nu \bmod s = j\} \times [n]$ (compare `manuscript.tex:300`). On rectangular
  sinograms with $m < n$, $[m] \times \{\nu \in [m] \mid \dots\}$ omits columns $\nu \ge m$ and
  fails to partition $[m] \times [n]$, while on square grids $m = n$ it duplicates
  $\mathcal{P}_{\mathrm{det}}^s$ so its intersection with $\mathcal{P}_{\mathrm{det}}^s$ is
  $\mathcal{P}_{\mathrm{det}}^s \neq \mathcal{P}_{\mathrm{lat}}^s$. Moreover, in
  `manuscript.tex:400`, intersecting $s$-way angular and $s$-way detector partitions yields an
  $s \times s$ residue grid (`latticePartition m n s`), whereas $\mathcal{P}_{\mathrm{lat}}^d$ with
  $s = d^2$ has $d \times d$ residue classes (`latticePartition m n d`, recovered when each
  directional partition uses $d$ splits). All counterexamples and repaired identities are proved
  below; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2607_10898

open Finset Matrix
open scoped BigOperators

section SinglePartitionSchemes

/-- Single residue-class subset $\Omega_{\mathrm{lat}}^{(a, b)} = \{(j, l) \in [m] \times [n] \mid
j \bmod d = a,\; l \bmod d = b\}$ of regular $d \times d$ lattice splitting
(`manuscript.tex:283-290`, 0-indexed residue representatives `a, b : Fin d`). -/
def latticePart (m n d : ℕ) (a b : Fin d) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p : Fin m × Fin n ↦ p.1.1 % d = a.1 ∧ p.2.1 % d = b.1

@[simp, grind =]
theorem mem_latticePart_iff {m n d : ℕ} {a b : Fin d} {p : Fin m × Fin n} :
    p ∈ latticePart m n d a b ↔ p.1.1 % d = a.1 ∧ p.2.1 % d = b.1 := by
  simp [latticePart]

theorem latticePart_disjoint {m n d : ℕ} {u v : Fin d × Fin d} (huv : u ≠ v) :
    Disjoint (latticePart m n d u.1 u.2) (latticePart m n d v.1 v.2) := by
  rw [Finset.disjoint_left]
  intro p hpu hpv
  rw [mem_latticePart_iff] at hpu hpv
  apply huv
  ext
  · exact hpu.1.symm.trans hpv.1
  · exact hpu.2.symm.trans hpv.2

theorem biUnion_latticePart_eq_univ (m n d : ℕ) (hd : 0 < d) :
    (Finset.univ : Finset (Fin d × Fin d)).biUnion (fun uv ↦ latticePart m n d uv.1 uv.2) =
      Finset.univ := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_latticePart_iff, true_and, iff_true]
  exact ⟨(⟨p.1.1 % d, Nat.mod_lt _ hd⟩, ⟨p.2.1 % d, Nat.mod_lt _ hd⟩), rfl, rfl⟩

/-- Regular $d \times d$ lattice partition $\mathcal{P}_{\mathrm{lat}}^d$ (`manuscript.tex:275-291`)
of the sinogram index grid $[m] \times [n]$, collecting all nonempty patch-offset residue classes
$\Omega_{\mathrm{lat}}^{(a, b)}$. When $m \ge d$ and $n \ge d$, all $d^2$ parts are nonempty so
$|\mathcal{P}_{\mathrm{lat}}^d| = d^2$. -/
def latticePartition (m n d : ℕ) (hd : 0 < d) :
    Finpartition (Finset.univ : Finset (Fin m × Fin n)) :=
  Finpartition.ofErase
    ((Finset.univ : Finset (Fin d × Fin d)).image fun uv ↦ latticePart m n d uv.1 uv.2)
    (by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro s hs t ht hst
      rcases Finset.mem_image.mp hs with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp ht with ⟨v, _, rfl⟩
      have huv : u ≠ v := fun h ↦ hst (by rw [h])
      exact latticePart_disjoint huv)
    (by
      rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion]
      exact biUnion_latticePart_eq_univ m n d hd)

theorem mem_parts_latticePartition_iff {m n d : ℕ} (hd : 0 < d)
    {Ω : Finset (Fin m × Fin n)} :
    Ω ∈ (latticePartition m n d hd).parts ↔
      Ω.Nonempty ∧ ∃ a b : Fin d, latticePart m n d a b = Ω := by
  simp only [latticePartition, Finpartition.ofErase, Finset.mem_erase, Finset.bot_eq_empty,
    Finset.nonempty_iff_ne_empty, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]

theorem latticePart_nonempty {m n d : ℕ} (hm : d ≤ m) (hn : d ≤ n) (a b : Fin d) :
    (latticePart m n d a b).Nonempty := by
  refine ⟨(⟨a.1, lt_of_lt_of_le a.2 hm⟩, ⟨b.1, lt_of_lt_of_le b.2 hn⟩), ?_⟩
  rw [mem_latticePart_iff]
  exact ⟨Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2⟩

/-- When $d \le m$ and $d \le n$, every residue class $(a, b) \in [d] \times [d]$ is distinct and
nonempty, so $|\mathcal{P}_{\mathrm{lat}}^d| = d^2$ (`manuscript.tex:267,273`). -/
theorem card_parts_latticePartition {m n d : ℕ} (hd : 0 < d) (hm : d ≤ m) (hn : d ≤ n) :
    (latticePartition m n d hd).parts.card = d ^ 2 := by
  have hparts : (latticePartition m n d hd).parts =
      (Finset.univ : Finset (Fin d × Fin d)).image (fun uv ↦ latticePart m n d uv.1 uv.2) := by
    ext Ω
    rw [mem_parts_latticePartition_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨_, a, b, rfl⟩
      exact ⟨a, b, rfl⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨latticePart_nonempty hm hn a b, a, b, rfl⟩
  rw [hparts, Finset.card_image_of_injective]
  · simp [sq]
  · intro u v huv
    by_contra hne
    have hdisj := latticePart_disjoint (m := m) (n := n) hne
    obtain ⟨p, hp⟩ := latticePart_nonempty hm hn u.1 u.2
    have hpv : p ∈ latticePart m n d v.1 v.2 := by
      dsimp only at huv
      rwa [← huv]
    exact Finset.disjoint_left.mp hdisj hp hpv

/-- Single angular-split subset $\Omega_{\mathrm{ang}}^a = \{j \in [m] \mid j \bmod s = a\} \times
[n]$ isolating projection angles uniformly modulo $s$ (`manuscript.tex:300`). -/
def angularPart (m n s : ℕ) (a : Fin s) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p : Fin m × Fin n ↦ p.1.1 % s = a.1

@[simp, grind =]
theorem mem_angularPart_iff {m n s : ℕ} {a : Fin s} {p : Fin m × Fin n} :
    p ∈ angularPart m n s a ↔ p.1.1 % s = a.1 := by
  simp [angularPart]

/-- Row-wise saturation property of angular subsets (`supplement.tex:123`): membership of $(i, j)$
in $\Omega_{\mathrm{ang}}^a$ depends solely on the projection angle $i$, so every projection angle
is either completely inside $\Omega_{\mathrm{ang}}^a$ or completely inside its complement. -/
theorem mem_angularPart_iff_same_angle {m n s : ℕ} {a : Fin s} {i : Fin m} {j j' : Fin n} :
    (i, j) ∈ angularPart m n s a ↔ (i, j') ∈ angularPart m n s a := by
  simp

theorem angularPart_disjoint {m n s : ℕ} {a b : Fin s} (hab : a ≠ b) :
    Disjoint (angularPart m n s a) (angularPart m n s b) := by
  rw [Finset.disjoint_left]
  intro p hpa hpb
  rw [mem_angularPart_iff] at hpa hpb
  exact hab (Fin.ext (hpa.symm.trans hpb))

theorem biUnion_angularPart_eq_univ (m n s : ℕ) (hs : 0 < s) :
    (Finset.univ : Finset (Fin s)).biUnion (angularPart m n s) = Finset.univ := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_angularPart_iff, true_and, iff_true]
  exact ⟨⟨p.1.1 % s, Nat.mod_lt _ hs⟩, rfl⟩

/-- Regular $s$-split angular partition $\mathcal{P}_{\mathrm{ang}}^s$ (`manuscript.tex:300-306,
320`) partitioning $[m] \times [n]$ along whole projection angles modulo $s$. -/
def angularSplitPartition (m n s : ℕ) (hs : 0 < s) :
    Finpartition (Finset.univ : Finset (Fin m × Fin n)) :=
  Finpartition.ofErase
    ((Finset.univ : Finset (Fin s)).image (angularPart m n s))
    (by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
      exact angularPart_disjoint (fun h ↦ huv (by rw [h])))
    (by
      rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion]
      exact biUnion_angularPart_eq_univ m n s hs)

theorem mem_parts_angularSplitPartition_iff {m n s : ℕ} (hs : 0 < s)
    {Ω : Finset (Fin m × Fin n)} :
    Ω ∈ (angularSplitPartition m n s hs).parts ↔
      Ω.Nonempty ∧ ∃ a : Fin s, angularPart m n s a = Ω := by
  simp only [angularSplitPartition, Finpartition.ofErase, Finset.mem_erase, Finset.bot_eq_empty,
    Finset.nonempty_iff_ne_empty, Finset.mem_image, Finset.mem_univ, true_and]

/-- Every part of `angularSplitPartition` is angle-saturated (`supplement.tex:123`). -/
theorem angularSplitPartition_mem_iff_same_angle {m n s : ℕ} {hs : 0 < s}
    {Ω : Finset (Fin m × Fin n)} (hΩ : Ω ∈ (angularSplitPartition m n s hs).parts)
    (i : Fin m) (j j' : Fin n) :
    (i, j) ∈ Ω ↔ (i, j') ∈ Ω := by
  rw [mem_parts_angularSplitPartition_iff] at hΩ
  rcases hΩ with ⟨_, a, rfl⟩
  exact mem_angularPart_iff_same_angle

/-- Regular angular partition $\mathcal{P}_{\mathrm{ang}}^d$ parameterized by the base factor $d$
with $s = d^2$ angular splits (`manuscript.tex:298-307`). -/
def angularPartition (m n d : ℕ) (hd : 0 < d) :
    Finpartition (Finset.univ : Finset (Fin m × Fin n)) :=
  angularSplitPartition m n (d ^ 2) (pow_pos hd 2)

theorem card_parts_angularSplitPartition {m n s : ℕ} (hs : 0 < s) (hm : s ≤ m) (hn : 0 < n) :
    (angularSplitPartition m n s hs).parts.card = s := by
  have hnonempty : ∀ a : Fin s, (angularPart m n s a).Nonempty := fun a ↦
    ⟨(⟨a.1, lt_of_lt_of_le a.2 hm⟩, ⟨0, hn⟩), by simp [Nat.mod_eq_of_lt a.2]⟩
  have hparts : (angularSplitPartition m n s hs).parts =
      (Finset.univ : Finset (Fin s)).image (angularPart m n s) := by
    ext Ω
    rw [mem_parts_angularSplitPartition_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, a, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨ha ▸ hnonempty a, a, ha⟩⟩
  rw [hparts, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    by_contra hne
    obtain ⟨p, hp⟩ := hnonempty a
    exact Finset.disjoint_left.mp (angularPart_disjoint hne) hp (hab ▸ hp)

/-- Single detector-column subset $\Omega_{\mathrm{det}}^b = [m] \times \{\nu \in [n] \mid
\nu \bmod s = b\}$ isolating detector columns uniformly modulo $s$ (`manuscript.tex:332`). -/
def detectorPart (m n s : ℕ) (b : Fin s) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p : Fin m × Fin n ↦ p.2.1 % s = b.1

@[simp, grind =]
theorem mem_detectorPart_iff {m n s : ℕ} {b : Fin s} {p : Fin m × Fin n} :
    p ∈ detectorPart m n s b ↔ p.2.1 % s = b.1 := by
  simp [detectorPart]

theorem detectorPart_disjoint {m n s : ℕ} {a b : Fin s} (hab : a ≠ b) :
    Disjoint (detectorPart m n s a) (detectorPart m n s b) := by
  rw [Finset.disjoint_left]
  intro p hpa hpb
  rw [mem_detectorPart_iff] at hpa hpb
  exact hab (Fin.ext (hpa.symm.trans hpb))

theorem biUnion_detectorPart_eq_univ (m n s : ℕ) (hs : 0 < s) :
    (Finset.univ : Finset (Fin s)).biUnion (detectorPart m n s) = Finset.univ := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_detectorPart_iff, true_and, iff_true]
  exact ⟨⟨p.2.1 % s, Nat.mod_lt _ hs⟩, rfl⟩

/-- Regular $s$-split detector partition $\mathcal{P}_{\mathrm{det}}^s$ (`manuscript.tex:328-334`)
partitioning $[m] \times [n]$ along detector columns modulo $s$. -/
def detectorSplitPartition (m n s : ℕ) (hs : 0 < s) :
    Finpartition (Finset.univ : Finset (Fin m × Fin n)) :=
  Finpartition.ofErase
    ((Finset.univ : Finset (Fin s)).image (detectorPart m n s))
    (by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
      exact detectorPart_disjoint (fun h ↦ huv (by rw [h])))
    (by
      rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion]
      exact biUnion_detectorPart_eq_univ m n s hs)

theorem mem_parts_detectorSplitPartition_iff {m n s : ℕ} (hs : 0 < s)
    {Ω : Finset (Fin m × Fin n)} :
    Ω ∈ (detectorSplitPartition m n s hs).parts ↔
      Ω.Nonempty ∧ ∃ b : Fin s, detectorPart m n s b = Ω := by
  simp only [detectorSplitPartition, Finpartition.ofErase, Finset.mem_erase, Finset.bot_eq_empty,
    Finset.nonempty_iff_ne_empty, Finset.mem_image, Finset.mem_univ, true_and]

theorem card_parts_detectorSplitPartition {m n s : ℕ} (hs : 0 < s) (hm : 0 < m) (hn : s ≤ n) :
    (detectorSplitPartition m n s hs).parts.card = s := by
  have hnonempty : ∀ b : Fin s, (detectorPart m n s b).Nonempty := fun b ↦
    ⟨(⟨0, hm⟩, ⟨b.1, lt_of_lt_of_le b.2 hn⟩), by simp [Nat.mod_eq_of_lt b.2]⟩
  have hparts : (detectorSplitPartition m n s hs).parts =
      (Finset.univ : Finset (Fin s)).image (detectorPart m n s) := by
    ext Ω
    rw [mem_parts_detectorSplitPartition_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, b, hb⟩ ↦ ⟨b, hb⟩, fun ⟨b, hb⟩ ↦ ⟨hb ▸ hnonempty b, b, hb⟩⟩
  rw [hparts, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    by_contra hne
    obtain ⟨p, hp⟩ := hnonempty a
    exact Finset.disjoint_left.mp (detectorPart_disjoint hne) hp (hab ▸ hp)

/-- Irregular $d \times d$ lattice splitting (`manuscript.tex:294-296`): a partition of a
$(d \cdot M) \times (d \cdot N)$ sinogram into $d^2$ subsets obtained by assigning a bijection
(permutation of split labels `Fin (d ^ 2)`) independently inside each $d \times d$ patch
$(p, q) \in [M] \times [N]$, so every split contains exactly one pixel per $d \times d$ patch. -/
def IsIrregularLatticePartition {M N d : ℕ} (hd : 0 < d)
    (P : Finpartition (Finset.univ : Finset (Fin (d * M) × Fin (d * N)))) : Prop :=
  ∃ assign : Fin M → Fin N → (Fin d × Fin d ≃ Fin (d ^ 2)),
    P.parts = ((Finset.univ : Finset (Fin (d ^ 2))).image fun k ↦
      Finset.univ.filter fun p : Fin (d * M) × Fin (d * N) ↦
        assign ⟨p.1.1 / d, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using p.1.2)⟩
          ⟨p.2.1 / d, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using p.2.2)⟩
          (⟨p.1.1 % d, Nat.mod_lt _ hd⟩, ⟨p.2.1 % d, Nat.mod_lt _ hd⟩) = k).erase ∅

@[simp]
theorem isIrregularLatticePartition_iff {M N d : ℕ} (hd : 0 < d)
    (P : Finpartition (Finset.univ : Finset (Fin (d * M) × Fin (d * N)))) :
    IsIrregularLatticePartition hd P ↔
      ∃ assign : Fin M → Fin N → (Fin d × Fin d ≃ Fin (d ^ 2)),
        P.parts = ((Finset.univ : Finset (Fin (d ^ 2))).image fun k ↦
          Finset.univ.filter fun p : Fin (d * M) × Fin (d * N) ↦
            assign ⟨p.1.1 / d, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using p.1.2)⟩
              ⟨p.2.1 / d, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using p.2.2)⟩
              (⟨p.1.1 % d, Nat.mod_lt _ hd⟩, ⟨p.2.1 % d, Nat.mod_lt _ hd⟩) = k).erase ∅ :=
  Iff.rfl

/-- Regular $d \times d$ lattice splitting on a $(d \cdot M) \times (d \cdot N)$ sinogram is a
special case of `IsIrregularLatticePartition` (choosing the same canonical bijection
`Fin d × Fin d ≃ Fin (d ^ 2)` on every $d \times d$ patch). -/
theorem isIrregularLatticePartition_latticePartition {M N d : ℕ} (hd : 0 < d) :
    IsIrregularLatticePartition hd (latticePartition (d * M) (d * N) d hd) := by
  let e : Fin d × Fin d ≃ Fin (d ^ 2) :=
    finProdFinEquiv.trans (finCongr (by ring))
  refine ⟨fun _ _ ↦ e, ?_⟩
  simp only [latticePartition, Finpartition.ofErase, Finset.bot_eq_empty]
  congr 1
  ext Ω
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨uv, rfl⟩
    refine ⟨e uv, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_latticePart_iff]
    rw [e.apply_eq_iff_eq, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  · rintro ⟨k, rfl⟩
    refine ⟨e.symm k, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_latticePart_iff]
    rw [← e.eq_symm_apply, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]

/-- Existence of a genuinely irregular (`≠ latticePartition`) $2 \times 2$ patch partition on a
$4 \times 4$ sinogram (`manuscript.tex:294-296`): permuting the split labels on patch $(1, 0)$ via
`Equiv.swap 0 1` produces a valid `IsIrregularLatticePartition` strictly distinct from
`latticePartition 4 4 2`. -/
theorem exists_strict_irregularLatticePartition :
    ∃ P : Finpartition (Finset.univ : Finset (Fin (2 * 2) × Fin (2 * 2))),
      IsIrregularLatticePartition (by decide : 0 < 2) P ∧
        P ≠ latticePartition (2 * 2) (2 * 2) 2 (by decide) := by
  let e₀ : Fin 2 × Fin 2 ≃ Fin (2 ^ 2) :=
    finProdFinEquiv.trans (finCongr (by ring))
  let assign : Fin 2 → Fin 2 → (Fin 2 × Fin 2 ≃ Fin (2 ^ 2)) :=
    fun p q ↦ if p = 1 ∧ q = 0 then e₀.trans (Equiv.swap 0 1) else e₀
  let partOf : Fin (2 ^ 2) → Finset (Fin (2 * 2) × Fin (2 * 2)) := fun k ↦
    Finset.univ.filter fun p : Fin (2 * 2) × Fin (2 * 2) ↦
      assign ⟨p.1.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
        ⟨p.2.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
        (⟨p.1.1 % 2, Nat.mod_lt _ (by decide)⟩, ⟨p.2.1 % 2, Nat.mod_lt _ (by decide)⟩) = k
  let P : Finpartition (Finset.univ : Finset (Fin (2 * 2) × Fin (2 * 2))) :=
    Finpartition.ofErase ((Finset.univ : Finset (Fin (2 ^ 2))).image partOf)
      (by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro u hu v hv huv
        rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
        change Disjoint (partOf a) (partOf b)
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [partOf, Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
        exact huv (by rw [← hxa, hxb]))
      (by
        rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion]
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, partOf, Finset.mem_filter, true_and,
          iff_true]
        exact ⟨_, rfl⟩)
  refine ⟨P, ⟨assign, rfl⟩, ?_⟩
  intro hEq
  have hpart0_mem : partOf 0 ∈ P.parts := by
    simp only [P, Finpartition.ofErase, Finset.mem_erase, Finset.bot_eq_empty, ne_eq,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, 0, rfl⟩
    intro hemp
    have h00 : ((0 : Fin 4), (0 : Fin 4)) ∈ partOf 0 := by
      dsimp only [partOf, assign, e₀]
      decide
    rw [hemp] at h00
    exact Finset.notMem_empty _ h00
  rw [hEq, mem_parts_latticePartition_iff] at hpart0_mem
  rcases hpart0_mem with ⟨_, a, b, hab⟩
  have h00_in : ((0 : Fin 4), (0 : Fin 4)) ∈ latticePart 4 4 2 a b := by
    rw [hab]
    dsimp only [partOf, assign, e₀]
    decide
  have h20_not : ((2 : Fin 4), (0 : Fin 4)) ∉ latticePart 4 4 2 a b := by
    rw [hab]
    dsimp only [partOf, assign, e₀]
    decide
  rw [mem_latticePart_iff] at h00_in h20_not
  exact h20_not ⟨by simpa using h00_in.1, h00_in.2⟩

/-- Irregular angular splitting (`manuscript.tex:309-311`): a partition of an $(s \cdot M) \times
n$ sinogram into $s$ subsets that masks entire projection angles and selects one projection angle
in each consecutive block of $s$ angles. -/
def IsIrregularAngularPartition {M n s : ℕ} (hs : 0 < s)
    (P : Finpartition (Finset.univ : Finset (Fin (s * M) × Fin n))) : Prop :=
  (∀ Ω ∈ P.parts, ∀ i : Fin (s * M), ∀ j j' : Fin n, (i, j) ∈ Ω ↔ (i, j') ∈ Ω) ∧
    ∃ assign : Fin M → (Fin s ≃ Fin s),
      P.parts = ((Finset.univ : Finset (Fin s)).image fun k ↦
        Finset.univ.filter fun p : Fin (s * M) × Fin n ↦
          assign ⟨p.1.1 / s, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using p.1.2)⟩
            ⟨p.1.1 % s, Nat.mod_lt _ hs⟩ = k).erase ∅

@[simp]
theorem isIrregularAngularPartition_iff {M n s : ℕ} (hs : 0 < s)
    (P : Finpartition (Finset.univ : Finset (Fin (s * M) × Fin n))) :
    IsIrregularAngularPartition hs P ↔
      (∀ Ω ∈ P.parts, ∀ i : Fin (s * M), ∀ j j' : Fin n, (i, j) ∈ Ω ↔ (i, j') ∈ Ω) ∧
        ∃ assign : Fin M → (Fin s ≃ Fin s),
          P.parts = ((Finset.univ : Finset (Fin s)).image fun k ↦
            Finset.univ.filter fun p : Fin (s * M) × Fin n ↦
              assign ⟨p.1.1 / s, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using p.1.2)⟩
                ⟨p.1.1 % s, Nat.mod_lt _ hs⟩ = k).erase ∅ :=
  Iff.rfl

/-- Regular angular splitting on an $(s \cdot M) \times n$ grid is a special case of irregular
angular splitting (choosing the identity permutation on every block of $s$ consecutive angles). -/
theorem isIrregularAngularPartition_angularSplitPartition {M n s : ℕ} (hs : 0 < s) :
    IsIrregularAngularPartition hs (angularSplitPartition (s * M) n s hs) := by
  refine ⟨fun _ hΩ i j j' ↦ angularSplitPartition_mem_iff_same_angle hΩ i j j',
    fun _ ↦ Equiv.refl (Fin s), ?_⟩
  simp only [angularSplitPartition, Finpartition.ofErase, Finset.bot_eq_empty, Equiv.refl_apply,
    Fin.ext_iff]
  rfl

/-- Every part of an irregular angular partition is angle-saturated (masks entire projection rows),
just like regular angular splitting (`manuscript.tex:310`). -/
theorem IsIrregularAngularPartition.mem_iff_same_angle {M n s : ℕ} {hs : 0 < s}
    {P : Finpartition (Finset.univ : Finset (Fin (s * M) × Fin n))}
    (hP : IsIrregularAngularPartition hs P) {Ω : Finset (Fin (s * M) × Fin n)}
    (hΩ : Ω ∈ P.parts) (i : Fin (s * M)) (j j' : Fin n) :
    (i, j) ∈ Ω ↔ (i, j') ∈ Ω :=
  hP.1 Ω hΩ i j j'

end SinglePartitionSchemes

section MultiPartitionInvariance

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Joint angular-and-detector self-supervised loss $\mathcal{L}_{\mathrm{mult}}^d(\theta)$
(`manuscript.tex:338-343`) aggregating $s = d^2$ angular splits and $s = d^2$ detector splits. -/
noncomputable def jointAngularDetectorLoss {X : Type*} {m n d : ℕ} (hd : 0 < d)
    (A : X → Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ → X)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : X → X) (y : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  let s := d ^ 2
  let hs : 0 < s := pow_pos hd 2
  (s : ℝ)⁻¹ *
      (∑ Ω ∈ (angularSplitPartition m n s hs).parts,
        frobeniusNormSq
          (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ y))))) - maskSinogram Ω y)) +
    (s : ℝ)⁻¹ *
      (∑ Ω ∈ (detectorSplitPartition m n s hs).parts,
        frobeniusNormSq
          (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ y))))) - maskSinogram Ω y))

theorem jointAngularDetectorLoss_def {X : Type*} {m n d : ℕ} (hd : 0 < d)
    (A : X → Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ → X)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : X → X) (y : Matrix (Fin m) (Fin n) ℝ) :
    jointAngularDetectorLoss hd A B g fθ y =
      let s := d ^ 2
      let hs : 0 < s := pow_pos hd 2
      (s : ℝ)⁻¹ *
          (∑ Ω ∈ (angularSplitPartition m n s hs).parts,
            frobeniusNormSq
              (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ y))))) - maskSinogram Ω y)) +
        (s : ℝ)⁻¹ *
          (∑ Ω ∈ (detectorSplitPartition m n s hs).parts,
            frobeniusNormSq
              (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ y))))) - maskSinogram Ω y)) :=
  rfl

/-- Whenever $d^2 \le m$ and $d^2 \le n$, all $s = d^2$ angular splits and all $s = d^2$ detector
splits are nonempty, so `jointAngularDetectorLoss` ($\mathcal{L}_{\mathrm{mult}}^d(\theta)$,
`manuscript.tex:338-343`) decomposes into the sum of the single-partition data-domain losses
`dataDomainLoss` on $\mathcal{P}_{\mathrm{ang}}^{d^2}$ and $\mathcal{P}_{\mathrm{det}}^{d^2}$. -/
theorem jointAngularDetectorLoss_eq_add_dataDomainLoss {X : Type*} {m n d : ℕ}
    (hd : 0 < d) (hm : d ^ 2 ≤ m) (hn : d ^ 2 ≤ n)
    (A : X → Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ → X)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : X → X) (y : Matrix (Fin m) (Fin n) ℝ) :
    jointAngularDetectorLoss hd A B g fθ y =
      dataDomainLoss (angularSplitPartition m n (d ^ 2) (pow_pos hd 2)) A B g fθ y +
        dataDomainLoss (detectorSplitPartition m n (d ^ 2) (pow_pos hd 2)) A B g fθ y := by
  have hs : 0 < d ^ 2 := pow_pos hd 2
  have hm_pos : 0 < m := lt_of_lt_of_le hs hm
  have hn_pos : 0 < n := lt_of_lt_of_le hs hn
  rw [jointAngularDetectorLoss_def, dataDomainLoss_def, dataDomainLoss_def,
    card_parts_angularSplitPartition hs hm hn_pos,
    card_parts_detectorSplitPartition hs hm_pos hn]

/-- Multi-partition self-supervised data-domain loss (`manuscript.tex:359-371`) summing the masked
prediction residuals across a family $\mathcal{P}_1, \dots, \mathcal{P}_K$ of partitions of
$\Omega = \iota \times \kappa$. -/
noncomputable def multiPartitionLoss {X α : Type*} (S : Finset α)
    (P : α → Finpartition (Finset.univ : Finset (ι × κ)))
    (A : X → Matrix ι κ ℝ) (B : Matrix ι κ ℝ → X)
    (g : Finset (ι × κ) → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (fθ : X → X) (y : Matrix ι κ ℝ) : ℝ :=
  ∑ k ∈ S, ∑ Ω ∈ (P k).parts,
    frobeniusNormSq
      (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ y))))) - maskSinogram Ω y)

theorem multiPartitionLoss_def {X α : Type*} (S : Finset α)
    (P : α → Finpartition (Finset.univ : Finset (ι × κ)))
    (A : X → Matrix ι κ ℝ) (B : Matrix ι κ ℝ → X)
    (g : Finset (ι × κ) → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (fθ : X → X) (y : Matrix ι κ ℝ) :
    multiPartitionLoss S P A B g fθ y =
      ∑ k ∈ S, ∑ Ω ∈ (P k).parts,
        frobeniusNormSq
          (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ y))))) - maskSinogram Ω y) := rfl

/-- Multi-partition assembled mapping (`manuscript.tex:374`):
$\hat{f}^{\mathcal{P}}(y) = \frac{1}{|S|} \sum_{k \in S} f^{\mathcal{P}_k}(y)$. -/
noncomputable def multiPartitionAssembledMap {α : Type*} (S : Finset α)
    (P : α → Finpartition (Finset.univ : Finset (ι × κ)))
    (f : Matrix ι κ ℝ → Matrix ι κ ℝ) (y : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  (S.card : ℝ)⁻¹ • ∑ k ∈ S, assembleMap (P k) f y

theorem multiPartitionAssembledMap_def {α : Type*} (S : Finset α)
    (P : α → Finpartition (Finset.univ : Finset (ι × κ)))
    (f : Matrix ι κ ℝ → Matrix ι κ ℝ) :
    multiPartitionAssembledMap S P f =
      fun y ↦ (S.card : ℝ)⁻¹ • ∑ k ∈ S, assembleMap (P k) f y := rfl

/-- Intersection partition $\tilde{\mathcal{P}} = \bigwedge_{k \in S} \mathcal{P}_k$ of a finite
family of partitions (`manuscript.tex:376-382`), constructed via the `SemilatticeInf` structure on
`Finpartition` (retaining all nonempty intersections $\bigcap_{k \in S} \Omega_k^{j_k}$). -/
def intersectionFinpartition {α : Type*}
    (S : Finset α) (P : α → Finpartition (Finset.univ : Finset (ι × κ))) :
    Finpartition (Finset.univ : Finset (ι × κ)) :=
  S.inf P

theorem intersectionFinpartition_def {α : Type*}
    (S : Finset α) (P : α → Finpartition (Finset.univ : Finset (ι × κ))) :
    intersectionFinpartition S P = S.inf P := rfl

theorem intersectionFinpartition_le {α : Type*}
    {S : Finset α} (P : α → Finpartition (Finset.univ : Finset (ι × κ))) {k : α} (hk : k ∈ S) :
    intersectionFinpartition S P ≤ P k :=
  Finset.inf_le hk

/-- Every part $\tilde{\Omega}$ of `intersectionFinpartition S P` is contained in a part of `P k`
for each $k \in S$ (`supplement.tex:14-18`). -/
theorem subset_part_of_mem_intersectionFinpartition {α : Type*}
    {S : Finset α} (P : α → Finpartition (Finset.univ : Finset (ι × κ)))
    {Ω : Finset (ι × κ)} (hΩ : Ω ∈ (intersectionFinpartition S P).parts)
    {k : α} (hk : k ∈ S) :
    ∃ Ωk ∈ (P k).parts, Ω ⊆ Ωk :=
  intersectionFinpartition_le P hk hΩ

private lemma part_inf_eq {α' : Type*} [DecidableEq α'] {u : Finset α'}
    (P Q : Finpartition u) {p : α'} (hp : p ∈ u) :
    (P ⊓ Q).part p = P.part p ∩ Q.part p := by
  have hP_mem : P.part p ∈ P.parts := P.part_mem.mpr hp
  have hQ_mem : Q.part p ∈ Q.parts := Q.part_mem.mpr hp
  have hp_in : p ∈ P.part p ∩ Q.part p :=
    Finset.mem_inter.mpr ⟨P.mem_part_self.mpr hp, Q.mem_part_self.mpr hp⟩
  have hinter_mem : P.part p ∩ Q.part p ∈ (P ⊓ Q).parts := by
    rw [Finpartition.parts_inf, Finset.mem_erase]
    refine ⟨Finset.Nonempty.ne_empty ⟨p, hp_in⟩, ?_⟩
    rw [Finset.mem_image]
    exact ⟨(P.part p, Q.part p), Finset.mem_product.mpr ⟨hP_mem, hQ_mem⟩, rfl⟩
  exact (P ⊓ Q).part_eq_of_mem hinter_mem hp_in

private lemma part_intersectionFinpartition_eq {α : Type*}
    (S : Finset α) (P : α → Finpartition (Finset.univ : Finset (ι × κ))) (p : ι × κ) :
    (intersectionFinpartition S P).part p = S.inf fun k ↦ (P k).part p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [intersectionFinpartition, Finset.inf_empty]
    let T : Finpartition (Finset.univ : Finset (ι × κ)) := ⊤
    have htop_mem : T.part p ∈ T.parts := T.part_mem.mpr (Finset.mem_univ p)
    have hsub := Finpartition.parts_top_subset (Finset.univ : Finset (ι × κ)) htop_mem
    simpa [T, Finset.top_eq_univ] using Finset.mem_singleton.mp hsub
  | @insert a s ha ih =>
    rw [intersectionFinpartition_def, Finset.inf_insert, Finset.inf_insert,
      part_inf_eq _ _ (Finset.mem_univ p), ← intersectionFinpartition_def, ih]

/-- Explicit tuple-intersection characterization of `intersectionFinpartition`: its parts are
precisely the nonempty intersections $\bigcap_{k \in S} \Omega_k$ as $(\Omega_k)_{k \in S}$ ranges
over choices $\Omega_k \in \mathcal{P}_k$ (`manuscript.tex:376-382`, discarding $\emptyset$ per
`Finpartition.bot_notMem`). -/
theorem mem_parts_intersectionFinpartition_iff {α : Type*}
    (S : Finset α) (P : α → Finpartition (Finset.univ : Finset (ι × κ)))
    {Ω : Finset (ι × κ)} :
    Ω ∈ (intersectionFinpartition S P).parts ↔
      Ω.Nonempty ∧
        ∃ choice : α → Finset (ι × κ),
          (∀ k ∈ S, choice k ∈ (P k).parts) ∧
          (S.inf choice) = Ω := by
  constructor
  · intro hΩ
    have hne : Ω.Nonempty := (intersectionFinpartition S P).nonempty_of_mem_parts hΩ
    obtain ⟨p, hp⟩ := hne
    refine ⟨⟨p, hp⟩, fun k ↦ (P k).part p,
      fun k _ ↦ (P k).part_mem.mpr (Finset.mem_univ p), ?_⟩
    rw [← part_intersectionFinpartition_eq S P p]
    exact (intersectionFinpartition S P).part_eq_of_mem hΩ hp
  · rintro ⟨⟨p, hp⟩, choice, hchoice, rfl⟩
    have hpart_eq : ∀ k ∈ S, choice k = (P k).part p := by
      intro k hk
      have hsub : S.inf choice ⊆ choice k := Finset.inf_le hk
      have hp_k : p ∈ choice k := hsub hp
      exact ((P k).part_eq_of_mem (hchoice k hk) hp_k).symm
    have hinf_eq : S.inf choice = (intersectionFinpartition S P).part p := by
      rw [part_intersectionFinpartition_eq]
      exact Finset.inf_congr rfl hpart_eq
    rw [hinf_eq]
    exact (intersectionFinpartition S P).part_mem.mpr (Finset.mem_univ p)

/-- If each mapping $F_k$ ($k \in S$) is $\mathcal{P}_k$-invariant, then any weighted average or
sum $\frac{1}{|S|} \sum_{k \in S} F_k$ is invariant with respect to the intersection partition
$\tilde{\mathcal{P}} = \bigwedge_{k \in S} \mathcal{P}_k$ (`supplement.tex:4-21`). -/
theorem isPartitionInvariant_intersectionFinpartition_average {α : Type*}
    (S : Finset α) (P : α → Finpartition (Finset.univ : Finset (ι × κ)))
    (F : α → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (hF : ∀ k ∈ S, IsPartitionInvariant (P k) (F k)) :
    IsPartitionInvariant (intersectionFinpartition S P)
      (fun y ↦ (S.card : ℝ)⁻¹ • ∑ k ∈ S, F k y) := by
  intro Ω hΩ
  apply IsOmegaInvariant.smul
  apply IsOmegaInvariant.sum
  intro k hk
  exact ((hF k hk).mono (intersectionFinpartition_le P hk)) Ω hΩ

/-- **Invariance for multiple partitions** (`manuscript.tex:351-384`, proof in
`supplement.tex:4-21`):
Let $\mathcal{P}_1, \dots, \mathcal{P}_K$ be $K$ partitions of $\Omega = [m] \times [n]$ (stated
more generally for any finite index set $S$ of partitions on $\iota \times \kappa$). For any
sinogram mapping $f$ (in particular $f = A \circ f_{\theta^*} \circ B \circ g$ obtained by
minimizing the multi-partition loss $\mathcal{L}^Y$), the multi-partition assembled mapping
$\hat{f}^{\mathcal{P}} = \frac{1}{|S|} \sum_{k \in S} f^{\mathcal{P}_k}$ is
$\tilde{\mathcal{P}}$-invariant with respect to the intersection partition
$\tilde{\mathcal{P}} = \bigwedge_{k \in S} \mathcal{P}_k$. -/
theorem isPartitionInvariant_multiPartitionAssembledMap {α : Type*}
    (S : Finset α) (P : α → Finpartition (Finset.univ : Finset (ι × κ)))
    (f : Matrix ι κ ℝ → Matrix ι κ ℝ) :
    IsPartitionInvariant (intersectionFinpartition S P)
      (multiPartitionAssembledMap S P f) := by
  exact isPartitionInvariant_intersectionFinpartition_average S P
    (fun k ↦ assembleMap (P k) f)
    (fun k _ ↦ isPartitionInvariant_assembleMap (P k) f)

end MultiPartitionInvariance

section MultiPartitionFinSpecialization

/-- Specialization of multi-partition invariance to $K$-tuples of partitions indexed by `Fin K`,
matching the indexing $k = 1, \dots, K$ of `manuscript.tex:352-383`. -/
theorem isPartitionInvariant_multiPartitionAssembledMap_fin {m n : ℕ} (K : ℕ)
    (P : Fin K → Finpartition (Finset.univ : Finset (Fin m × Fin n)))
    (f : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :
    IsPartitionInvariant (intersectionFinpartition Finset.univ P)
      (multiPartitionAssembledMap Finset.univ P f) :=
  isPartitionInvariant_multiPartitionAssembledMap Finset.univ P f

end MultiPartitionFinSpecialization

section AngularDetectorIntersection

/-- Pairwise intersection of an angular split $\Omega_{\mathrm{ang}}^a$ and a detector split
$\Omega_{\mathrm{det}}^b$ is the exact lattice residue class $\Omega_{\mathrm{lat}}^{(a, b)}$. -/
@[simp]
theorem angularPart_inter_detectorPart (m n s : ℕ) (a b : Fin s) :
    angularPart m n s a ∩ detectorPart m n s b = latticePart m n s a b := by
  ext p
  simp [angularPart, detectorPart, latticePart]

/-- **$K = 2$ Angular-Detector Intersection Identity** (`manuscript.tex:400`):
The intersection (infimum) of the $s$-split angular partition $\mathcal{P}_{\mathrm{ang}}^s$ and
the $s$-split detector partition $\mathcal{P}_{\mathrm{det}}^s$ is identical to the regular
$s \times s$ lattice partition $\mathcal{P}_{\mathrm{lat}}^s$. In particular, when each directional
partition uses $d$ splits, their intersection equals $\mathcal{P}_{\mathrm{lat}}^d$ (with $d^2$
total splits). -/
theorem angularSplitPartition_inf_detectorSplitPartition_eq_latticePartition
    (m n s : ℕ) (hs : 0 < s) :
    angularSplitPartition m n s hs ⊓ detectorSplitPartition m n s hs =
      latticePartition m n s hs := by
  ext Ω
  rw [Finpartition.parts_inf, Finset.mem_erase, Finset.bot_eq_empty,
    ← Finset.nonempty_iff_ne_empty, mem_parts_latticePartition_iff]
  constructor
  · rintro ⟨hne, hmem⟩
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨⟨Ω₁, Ω₂⟩, hprod, rfl⟩
    rw [Finset.mem_product, mem_parts_angularSplitPartition_iff,
      mem_parts_detectorSplitPartition_iff] at hprod
    rcases hprod with ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩
    exact ⟨hne, a, b, (angularPart_inter_detectorPart m n s a b).symm⟩
  · rintro ⟨hne, a, b, rfl⟩
    have ha_ne : (angularPart m n s a).Nonempty :=
      hne.mono (by rw [← angularPart_inter_detectorPart]; exact Finset.inter_subset_left)
    have hb_ne : (detectorPart m n s b).Nonempty :=
      hne.mono (by rw [← angularPart_inter_detectorPart]; exact Finset.inter_subset_right)
    refine ⟨hne, Finset.mem_image.mpr ⟨(angularPart m n s a, detectorPart m n s b), ?_, ?_⟩⟩
    · rw [Finset.mem_product, mem_parts_angularSplitPartition_iff,
        mem_parts_detectorSplitPartition_iff]
      exact ⟨⟨ha_ne, a, rfl⟩, ⟨hb_ne, b, rfl⟩⟩
    · exact angularPart_inter_detectorPart m n s a b

/-- The 2-partition assembled mapping built from $\mathcal{P}_{\mathrm{ang}}^d$ ($d$ angular
splits) and $\mathcal{P}_{\mathrm{det}}^d$ ($d$ detector splits) is
$\mathcal{P}_{\mathrm{lat}}^d$-invariant (`manuscript.tex:400`). -/
theorem isPartitionInvariant_latticePartition_of_angular_detector (m n d : ℕ) (hd : 0 < d)
    (f : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :
    let P : Fin 2 → Finpartition (Finset.univ : Finset (Fin m × Fin n)) :=
      ![angularSplitPartition m n d hd, detectorSplitPartition m n d hd]
    IsPartitionInvariant (latticePartition m n d hd)
      (multiPartitionAssembledMap Finset.univ P f) := by
  intro P
  have hinf : intersectionFinpartition Finset.univ P = latticePartition m n d hd := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [intersectionFinpartition_def, huniv, Finset.inf_insert, Finset.inf_singleton]
    exact angularSplitPartition_inf_detectorSplitPartition_eq_latticePartition m n d hd
  rw [← hinf]
  exact isPartitionInvariant_multiPartitionAssembledMap Finset.univ P f

/-- Literal formula written in `manuscript.tex:324` for $\Omega_{\mathrm{ang}}^j$ on a sinogram
grid $[m] \times [n]$: $[m] \times \{\nu \in [m] \mid \nu \bmod s = j\}$ (restricting the second
coordinate $\nu < n$ to $\nu < m$). -/
def literalManuscript324AngularPart (m n s : ℕ) (j : Fin s) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p : Fin m × Fin n ↦ p.2.1 < m ∧ p.2.1 % s = j.1

/-- Counterexample 1 to the literal formula in `manuscript.tex:324` (documented in
`README.md#formalization-notes`): on any rectangular sinogram with $0 < m < n$ (such as the
sparse-view CT setting $m \ll n$ of LoDoPaB-CT and 2DeteCT), the union of the literal sets
$[m] \times \{\nu \in [m] \mid \nu \bmod s = j\}$ misses column $m < n$ and therefore does *not*
partition $[m] \times [n]$. -/
theorem biUnion_literalManuscript324AngularPart_ne_univ {m n s : ℕ} (hm : 0 < m) (hmn : m < n) :
    (Finset.univ : Finset (Fin s)).biUnion (literalManuscript324AngularPart m n s) ≠
      Finset.univ := by
  intro heq
  have hmem : ((⟨0, hm⟩, ⟨m, hmn⟩) : Fin m × Fin n) ∈ Finset.univ := Finset.mem_univ _
  rw [← heq, Finset.mem_biUnion] at hmem
  rcases hmem with ⟨j, _, hj⟩
  simp [literalManuscript324AngularPart] at hj

/-- Counterexample 2 to the literal formula in `manuscript.tex:324` + `manuscript.tex:400`: even
on a square sinogram $m = n \ge s \ge 2$, the literal formula $[m] \times \{\nu \in [m] \mid
\nu \bmod s = j\}$ equals $\Omega_{\mathrm{det}}^j$, so intersecting it with
$\mathcal{P}_{\mathrm{det}}^s$ yields $\mathcal{P}_{\mathrm{det}}^s \neq
\mathcal{P}_{\mathrm{lat}}^s$. -/
theorem detectorSplitPartition_ne_latticePartition {n s : ℕ} (hs : 2 ≤ s) (hn : s ≤ n) :
    detectorSplitPartition n n s (by omega) ≠ latticePartition n n s (by omega) := by
  intro heq
  have hcard_det : (detectorSplitPartition n n s (by omega)).parts.card = s := by
    have hnonempty : ∀ b : Fin s, (detectorPart n n s b).Nonempty := fun b ↦
      ⟨(⟨0, by omega⟩, ⟨b.1, lt_of_lt_of_le b.2 hn⟩), by simp [Nat.mod_eq_of_lt b.2]⟩
    have hparts : (detectorSplitPartition n n s (by omega)).parts =
        (Finset.univ : Finset (Fin s)).image (detectorPart n n s) := by
      ext Ω
      rw [mem_parts_detectorSplitPartition_iff]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, b, hb⟩ ↦ ⟨b, hb⟩, fun ⟨b, hb⟩ ↦ ⟨hb ▸ hnonempty b, b, hb⟩⟩
    rw [hparts, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      by_contra hne
      obtain ⟨p, hp⟩ := hnonempty a
      exact Finset.disjoint_left.mp (detectorPart_disjoint hne) hp (hab ▸ hp)
  have hcard_lat : (latticePartition n n s (by omega)).parts.card = s ^ 2 :=
    card_parts_latticePartition (by omega) hn hn
  have hcards_eq : s = s ^ 2 := by
    calc s = (detectorSplitPartition n n s (by omega)).parts.card := hcard_det.symm
      _ = (latticePartition n n s (by omega)).parts.card := by rw [heq]
      _ = s ^ 2 := hcard_lat
  nlinarith

/-- Counterexample 3 to the superscript convention in `manuscript.tex:400`: for $d \ge 2$ and
$s = d^2 \le \min(m, n)$, intersecting $\mathcal{P}_{\mathrm{ang}}^s$ ($s$ angular splits) with
$\mathcal{P}_{\mathrm{det}}^s$ ($s$ detector splits) produces $s^2 = d^4$ parts, which differs from
$\mathcal{P}_{\mathrm{lat}}^d$ ($d^2 = s$ parts). -/
theorem angularSplit_s_inf_detectorSplit_s_ne_latticePartition_d {m n d : ℕ}
    (hd : 2 ≤ d) (hm : d ^ 2 ≤ m) (hn : d ^ 2 ≤ n) :
    let s := d ^ 2
    let hs : 0 < s := by positivity
    angularSplitPartition m n s hs ⊓ detectorSplitPartition m n s hs ≠
      latticePartition m n d (by omega) := by
  intro s hs heq
  rw [angularSplitPartition_inf_detectorSplitPartition_eq_latticePartition] at heq
  have hc1 : (latticePartition m n s hs).parts.card = s ^ 2 :=
    card_parts_latticePartition hs hm hn
  have hc2 : (latticePartition m n d (by omega)).parts.card = d ^ 2 :=
    card_parts_latticePartition (by omega) (by nlinarith) (by nlinarith)
  have hcards : s ^ 2 = d ^ 2 := by
    calc s ^ 2 = (latticePartition m n s hs).parts.card := hc1.symm
      _ = (latticePartition m n d (by omega)).parts.card := by rw [heq]
      _ = d ^ 2 := hc2
  have hs_ge : 4 ≤ s := by
    dsimp [s]
    nlinarith
  have hd2_eq : d ^ 2 = s := rfl
  nlinarith

end AngularDetectorIntersection

end Papers.arxiv_2607_10898
