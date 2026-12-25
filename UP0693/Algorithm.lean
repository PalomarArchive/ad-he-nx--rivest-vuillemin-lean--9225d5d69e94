module

public import UP0693.Saving

@[expose] public section

namespace UP.Cover
open Set
open scoped Classical
noncomputable section
variable {A I : Type} (C : Cover A I)

def retained (b : C.Bit) : Prop := b = C.keep b.src b.v b.tag
def main (b : C.Bit) : Prop := C.retained b ∧ b.src = 0 ∧ b.v ≠ C.anchor
def weight (b : C.Bit) := C.r b.tag

theorem retained_test {a : C.Bit} (ha : C.retained a) (x : Set A) :
    C.test a x ↔ C.L a.tag x := by
  have t := congrArg Bit.lab ha
  change a.lab = C.g a.tag at t
  unfold test
  rw [t]
  exact (C.label ..).symm

theorem retained_dst {a : C.Bit} (ha : C.retained a) :
    a.dst = C.dest a.src a.v := congrArg Bit.dst ha

theorem aims_B {a : C.Bit} (ha : C.retained a) (t : a.dst = 1) : C.main a := by
  have e := (C.retained_dst ha).symm.trans t
  unfold dest at e
  split at e
  · exact ⟨ha,by assumption⟩
  · split at e <;> contradiction

theorem main_dst {a : C.Bit} (h : C.main a) : a.dst = 1 := by
  rw [C.retained_dst h.1,dest,if_pos h.2]

variable [Fintype A] [Fintype I] {u x : Set C.Bit}

/-- The case in which all bits of block A outside the row (A, v∗) are 0. The query
is saved in this row. -/
theorem noPositive (h : Hard C.accepts u x)
    (ready : ∀ i, C.keep 0 C.anchor i ∈ u)
    (clean : ∀ y, Off u x y → ∀ a ∈ y, C.retained a ∧ ¬ C.main a) : False := by
  apply C.saveRow h 0 C.anchor ready
  intro y z ey ez _ _
  have sub : C.proj z 0 ⊆ {C.anchor} := by
    rintro v ⟨a,ha,s,rfl⟩
    obtain ⟨p,q⟩ := clean z ez a ha
    exact show a.v = C.anchor from by_contra (fun ne => q ⟨p,s,ne⟩)
  obtain ⟨i⟩ := C.hitIndex
  refine ⟨C.nice.down sub (C.sub i _ (C.common i)),?_⟩
  intro a ha _
  exact C.down (preimage_mono sub)
    ((C.retained_test (clean y ey a ha).1 _).mpr (C.common _))

/-- The case in which the rows present in B do not form a member of Rᵢ. Either the
input is rejected, or a retained bit of smaller weight in the same row of A is
left unread. -/
theorem fallback (h : Hard C.accepts u x) (v : A) (i : I) (hn : v ≠ C.anchor)
    (pos : C.keep 0 v i ∈ x) (locked : C.keep 0 v i ∉ u)
    (ready : ∀ j, C.r j < C.r i → C.keep 0 v j ∈ u)
    (reserve : ∀ j, C.keep 0 C.anchor j ∈ u)
    (fail : ∀ y, Off u x y → ¬ minimalAt C.L C.r i (C.proj y 1)) : False := by
  let t : Set C.Bit := {a | a ∈ u ∧ a.src ≠ 1}
  have sub : t ⊆ u := fun _ p => p.1
  obtain ⟨y,e,k⟩ := h.read sub
  have test (z) (g : Off t y z) (p : C.accepts z) : C.L i (C.proj y 1) := by
    have hz := (e.trans (g.mono sub) _ locked).mp pos
    have a := (C.keep_test ..).mp (p.2 _ hz)
    change C.L i (C.proj z (C.dest 0 v)) at a
    rw [dest,if_pos ⟨rfl,hn⟩] at a
    rw [C.proj_locked g (fun b r hb => hb.2 r)]
    exact a
  by_cases a : C.L i (C.proj y 1)
  · have l : ∃ j, C.r j < C.r i ∧ C.L j (C.proj y 1) := by
      by_contra q
      exact fail y e ⟨a,fun j lt hj => q ⟨j,lt,hj⟩⟩
    obtain ⟨j,lt,hj⟩ := l
    apply C.savePresent k (b := C.keep 0 v j) ⟨ready j lt,by change (0:Block) ≠ 1; decide⟩
    · exact fun z g => ⟨_,(e.trans (g.mono sub) _ locked).mp pos,rfl,rfl⟩
    · intro z g _
      apply (C.keep_test ..).mpr
      change C.L j (C.proj z (C.dest 0 v))
      rw [dest,if_pos ⟨rfl,hn⟩]
      rw [←C.proj_locked g (fun b r hb => hb.2 r)]
      exact hj
  · exact k.save (i := C.keep 0 C.anchor i) ⟨reserve i,by change (0:Block) ≠ 1; decide⟩
      (fun z _ g _ _ p => (a (test z g p)).elim)

/-- The case in which a bit of block A with the tag i is 1. The bits of smaller
weight in its row have not been read, and the bits with target B and larger
weight are 0. -/
theorem positive (h : Hard C.accepts u x) (v : A) (i : I) (hn : v ≠ C.anchor)
    (pos : C.keep 0 v i ∈ x) (locked : C.keep 0 v i ∉ u)
    (ready : ∀ j, C.r j < C.r i → C.keep 0 v j ∈ u)
    (reserve : ∀ j, C.keep 0 C.anchor j ∈ u)
    (fresh : ∀ b j, C.keep 1 b j ∈ u)
    (seen : ∀ y, Off u x y → ∀ a ∈ y, a.dst = 1 → C.retained a ∧ C.r a.tag ≤ C.r i) :
    False := by
  let t : Set C.Bit := {a | a ∈ u ∧ (a.src = 1 → a.v ∈ C.holes i)}
  have sub : t ⊆ u := fun _ p => p.1
  obtain ⟨y,e,k⟩ := h.read sub
  obtain ⟨b,hb,sp⟩ := C.spare i (C.proj y 1)
  let r : Set C.Bit := {a | a ∈ t ∧ (a.src = 1 → a.v = b)}
  have st : r ⊆ t := fun _ p => p.1
  have su := st.trans sub
  obtain ⟨z,g,l⟩ := k.read st
  have fy := e.trans (g.mono sub)
  have diff (w) (d : Off r z w) : Away b (C.proj z 1) (C.proj w 1) := by
    intro a ne
    apply C.proj_at
    exact fun j p q => d j (fun hr => ne (q.symm.trans (hr.2 p)))
  have off (w) (d : Off t y w) : Off (C.holes i) (C.proj y 1) (C.proj w 1) := by
    intro a ne
    apply C.proj_at
    exact fun j p q => d j (fun ht => ne (q ▸ ht.2 p))
  by_cases m : minimalAt C.L C.r i (C.proj z 1)
  · apply C.saveRow l 1 b (fun j => ⟨⟨fresh b j,fun _ => hb⟩,fun _ => rfl⟩)
    intro w w' d d' _ hw
    have q := sp _ _ (off _ g) m (diff _ d)
    have q' := sp _ _ (off _ g) m (diff _ d')
    refine ⟨C.sub i _ ((q' i le_rfl).mp m.1),?_⟩
    intro a ha dst
    obtain ⟨p,le⟩ := seen w (fy.trans (d.mono su)) a ha dst
    have test := hw.2 a ha
    rw [dst] at test
    apply (C.retained_test p _).mpr
    exact (q' _ le).mp ((q _ le).mpr ((C.retained_test p _).mp test))
  · apply C.fallback l v i hn ((fy _ locked).mp pos) (fun q => locked (su q))
    · exact fun j hj => ⟨⟨ready j hj,fun e => (show (0:Block) ≠ 1 by decide) e |>.elim⟩,
        fun e => (show (0:Block) ≠ 1 by decide) e |>.elim⟩
    · exact fun j => ⟨⟨reserve j,fun e => (show (0:Block) ≠ 1 by decide) e |>.elim⟩,
        fun e => (show (0:Block) ≠ 1 by decide) e |>.elim⟩
    · intro w d mw
      have q := sp _ _ (off _ (g.trans (d.mono st))) mw (diff _ d).symm
      exact m ⟨(q _ le_rfl).mp mw.1,fun j lt a => mw.2 j lt ((q j lt.le).mpr a)⟩


theorem scanA (h : Hard C.accepts u x)
    (all : ∀ a, C.retained a → a ∈ u)
    (clean : ∀ y, Off u x y → ∀ a ∈ y, C.retained a) : False := by
  let s : Set C.Bit := {a | C.main a}
  obtain ⟨y,e,⟨zero,k⟩ | ⟨a,ma,pa,above,k⟩⟩ :=
    h.scan (s := s) (fun a ha => all a ha.1) C.weight
  · apply C.noPositive k
    · exact fun i => ⟨all _ rfl,fun hm => hm.2.2 rfl⟩
    · intro z g b hb
      exact ⟨clean z (e.trans (g.mono diff_subset)) b hb,
        fun m => zero b m ((g b (fun t => t.2 m)).mpr hb)⟩
  · have eq : a = C.keep 0 a.v a.tag := by
      exact Eq.trans ma.1 (by rw [ma.2.1])
    have locked : a ∉ Hard.rest u s C.weight a := fun q => (lt_irrefl _) (q.2 ma)
    apply C.positive k a.v a.tag ma.2.2 (eq ▸ pa) (by rwa [←eq])
    · exact fun j lt => ⟨all _ rfl,fun _ => lt⟩
    · exact fun j => ⟨all _ rfl,fun t => (t.2.2 rfl).elim⟩
    · exact fun b j => ⟨all _ rfl,fun t => ((show (1:Block) ≠ 0 by decide) t.2.1).elim⟩
    · intro z g b hb dst
      have ret := clean z (e.trans (g.mono (fun _ q => q.1))) b hb
      have mb := C.aims_B ret dst
      refine ⟨ret, Nat.le_of_not_gt (fun lt => ?_)⟩
      exact above b mb lt ((g b (fun t => (Nat.not_lt.mpr lt.le) (t.2 mb))).mpr hb)

theorem wins : ∃ t : Tree C.Bit, t.depth < Fintype.card C.Bit ∧
    ∀ x, t.eval x = true ↔ C.accepts x := by
  by_contra hn
  have h : Hard C.accepts univ ∅ := by
    rintro ⟨t,d,p⟩
    exact hn ⟨t,by simpa [size] using d,fun x => p x (fun i a => (a trivial).elim)⟩
  let s : Set C.Bit := {a | ¬C.retained a}
  obtain ⟨y,_,⟨zero,k⟩ | ⟨a,ma,pa,_,k⟩⟩ := h.scan (subset_univ s) (fun _ => 0)
  · apply C.scanA k (fun _ q => ⟨trivial,not_not.mpr q⟩)
    intro z g b hb
    by_contra q
    exact zero b q ((g b (fun t => t.2 q)).mpr hb)
  · exact C.saveExtras k (b := a) (fun _ => ⟨trivial,fun q => (q rfl).elim⟩) pa
      (fun q => (lt_irrefl _) (q.2 ma))
end
end UP.Cover
