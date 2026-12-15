import Target

import Mathlib

/- Stack validity and the elements preserved by each push. -/

private theorem after_iff_sublist (a : ℕ) (word : List ℕ) :
    zhaoTableFourContains231After a word = true ↔
      ∃ b c : ℕ, [b,c].Sublist word ∧ c < a ∧ a < b := by
  induction word with
  | nil => simp [zhaoTableFourContains231After]
  | cons u tail ih =>
    simp only [zhaoTableFourContains231After, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true, ih]
    constructor
    · rintro (⟨hau, c, hc, hca⟩ | ⟨b,c,hs,hca,hab⟩)
      · exact ⟨u, c, (List.singleton_sublist.mpr hc).cons_cons u, hca, hau⟩
      · exact ⟨b, c, hs.cons u, hca, hab⟩
    · rintro ⟨b,c,hs,hca,hab⟩
      rcases List.sublist_cons_iff.mp hs with hs | ⟨l, h, hs⟩
      · exact Or.inr ⟨b,c,hs,hca,hab⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact Or.inl ⟨hab,c,List.singleton_sublist.mp hs,hca⟩

theorem monotone_contains231_iff_sublist (word : List ℕ) :
    zhaoTableFourContains231 word = true ↔
      ∃ a b c : ℕ, [a,b,c].Sublist word ∧ c < a ∧ a < b := by
  induction word with
  | nil => simp [zhaoTableFourContains231]
  | cons u tail ih =>
    simp only [zhaoTableFourContains231, Bool.or_eq_true, after_iff_sublist, ih]
    constructor
    · rintro (⟨b,c,hs,hcu,hub⟩ | ⟨a,b,c,hs,hca,hab⟩)
      · exact ⟨u,b,c,hs.cons_cons u,hcu,hub⟩
      · exact ⟨a,b,c,hs.cons u,hca,hab⟩
    · rintro ⟨a,b,c,hs,hca,hab⟩
      rcases List.sublist_cons_iff.mp hs with hs | ⟨l,h,hs⟩
      · exact Or.inr ⟨a,b,c,hs,hca,hab⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact Or.inl ⟨b,c,hs,hca,hab⟩

private theorem push_splits (x : ℕ) (stack : List ℕ) :
    ∃ saved : List ℕ, stack = (zhaoTableFourPush x stack).1 ++ saved ∧
      (zhaoTableFourPush x stack).2 = x :: saved := by
  induction stack with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons u stack ih =>
    by_cases h : stack.any (fun t => decide ((x < u ∧ u < t) ∨ (t < u ∧ u < x))) = true
    · obtain ⟨saved,hp,hs⟩ := ih
      rcases he : zhaoTableFourPush x stack with ⟨p,newStack⟩
      simp only [he] at hp hs
      refine ⟨saved, ?_, ?_⟩
      · rw [zhaoTableFourPush, ite_eq_left h, he]
        exact congrArg (List.cons u) hp
      · rw [zhaoTableFourPush, ite_eq_left h, he]
        exact hs
    · refine ⟨u :: stack, ?_, ?_⟩
      · rw [zhaoTableFourPush, ite_eq_right h]
        rfl
      · rw [zhaoTableFourPush, ite_eq_right h]

theorem monotone_stack_sublist_of_output (input stack : List ℕ) :
    stack.Sublist (zhaoTableFourStackSort input stack) := by
  induction input generalizing stack with
  | nil => simp [zhaoTableFourStackSort]
  | cons x input ih =>
    obtain ⟨saved,hp,hs⟩ := push_splits x stack
    rcases he : zhaoTableFourPush x stack with ⟨p,newStack⟩
    simp only [he] at hp hs
    rw [zhaoTableFourStackSort, he]
    simp only
    rw [hp,hs]
    exact ((List.Sublist.cons x (.refl saved)).trans (ih _)).append_left p

theorem monotone_push_preserves_bottom (x : ℕ) (stack : List ℕ) (b : ℕ) :
    ∃ saved, (zhaoTableFourPush x (stack ++ [b])).2 = saved ++ [b] := by
  induction stack with
  | nil => exact ⟨[x], by simp [zhaoTableFourPush]⟩
  | cons u stack ih =>
    change ∃ saved, (zhaoTableFourPush x (u :: (stack ++ [b]))).2 = saved ++ [b]
    by_cases h : (stack ++ [b]).any (fun t => decide ((x<u ∧ u<t) ∨ (t<u ∧ u<x))) = true
    · obtain ⟨saved,hp⟩ := ih
      rcases he : zhaoTableFourPush x (stack ++ [b]) with ⟨p,s⟩
      simp only [he] at hp
      exact ⟨saved, by rw [zhaoTableFourPush, ite_eq_left h, he]; exact hp⟩
    · exact ⟨x :: u :: stack, by rw [zhaoTableFourPush, ite_eq_right h]; rfl⟩

theorem monotone_bottom_preserved (input stack : List ℕ) (b : ℕ) :
    (zhaoTableFourStackSort input (stack ++ [b])).getLast? = some b := by
  induction input generalizing stack with
  | nil => simp [zhaoTableFourStackSort]
  | cons x input ih =>
    obtain ⟨saved,hp⟩ := monotone_push_preserves_bottom x stack b
    rcases he : zhaoTableFourPush x (stack ++ [b]) with ⟨p,s⟩
    simp only [he] at hp
    simp only [zhaoTableFourStackSort, he, hp]
    rw [List.getLast?_append, ih saved]
    rfl


private theorem push_perm (x : ℕ) (stack : List ℕ) :
    (x :: stack).Perm ((zhaoTableFourPush x stack).1 ++ (zhaoTableFourPush x stack).2) := by
  obtain ⟨saved,hp,hs⟩ := push_splits x stack
  rw [hs]
  exact List.perm_cons_append_cons x (show stack.Perm ((zhaoTableFourPush x stack).1 ++ saved) from hp ▸ .refl _)

theorem monotone_process_perm (input stack : List ℕ) :
    (input ++ stack).Perm (zhaoTableFourStackSort input stack) := by
  induction input generalizing stack with
  | nil => simp [zhaoTableFourStackSort]
  | cons x input ih =>
    rcases he : zhaoTableFourPush x stack with ⟨p,s⟩
    have pperm : (x :: stack).Perm (p ++ s) := by
      simpa only [he] using push_perm x stack
    have move : (x :: (input ++ stack)).Perm (input ++ (x :: stack)) :=
      List.perm_cons_append_cons _ (.refl _)
    have swap : (input ++ (p ++ s)).Perm (p ++ (input ++ s)) := by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := input) (l₂ := p)).append_right s
    have hout := (ih s).append_left p
    rw [zhaoTableFourStackSort, he]
    exact move.trans ((pperm.append_left input).trans (swap.trans hout))

theorem monotone_pop_high_leads_to_231 {x y b : ℕ} {stack input : List ℕ}
    (hy : b < y)
    (hpop : (stack ++ [b]).any (fun t => decide ((x<y ∧ y<t) ∨ (t<y ∧ y<x))) = true) :
    zhaoTableFourContains231 (zhaoTableFourStackSort (x :: input) (y :: (stack ++ [b]))) = true := by
  let tail := zhaoTableFourStackSort (x :: input) (stack ++ [b])
  have heq : zhaoTableFourStackSort (x :: input) (y :: (stack ++ [b])) = y :: tail := by
    rcases hp : zhaoTableFourPush x (stack ++ [b]) with ⟨p,s⟩
    simp only [tail, zhaoTableFourStackSort, zhaoTableFourPush, ite_eq_left hpop, hp, List.cons_append]
  have last : tail.getLast? = some b := monotone_bottom_preserved (x :: input) stack b
  have ht : tail.dropLast ++ [b] = tail := List.dropLast_append_getLast? (l := tail) b (by simp [last])
  have above : ∃ v ∈ tail, y < v := by
    have hper := monotone_process_perm (x :: input) (stack ++ [b])
    obtain ⟨t, ht, hw⟩ := List.any_eq_true.mp hpop
    have hw' : (x < y ∧ y < t) ∨ (t < y ∧ y < x) := of_decide_eq_true hw
    rcases hw' with ⟨_, hty⟩ | ⟨_, hxy⟩
    · exact ⟨t, hper.mem_iff.mp (List.mem_append_right _ ht), hty⟩
    · exact ⟨x, hper.mem_iff.mp (by simp), hxy⟩
  obtain ⟨v,hv,hyv⟩ := above
  have hv' : v ∈ tail.dropLast := by
    rw [← ht] at hv
    exact (List.mem_append.mp hv).resolve_right (by
      simp only [List.mem_singleton]
      intro hvb
      omega)
  have hsub : [v,b].Sublist tail := by
    rw [← ht]
    exact (List.singleton_sublist.mpr hv').append (.refl _)
  rw [heq, monotone_contains231_iff_sublist]
  exact ⟨y,v,b,hsub.cons_cons y,hy,hyv⟩


theorem monotone_popped_le_bottom_of_sortable {x b : ℕ} {stack input : List ℕ}
    (hsorted : zhaoTableFourContains231
      (zhaoTableFourStackSort (x :: input) (stack ++ [b])) = false) :
    ∀ y ∈ (zhaoTableFourPush x (stack ++ [b])).1, y ≤ b := by
  induction stack with
  | nil => simp [zhaoTableFourPush]
  | cons u stack ih =>
    let rest := stack ++ [b]
    change zhaoTableFourContains231 (zhaoTableFourStackSort (x :: input) (u :: rest)) = false at hsorted
    change ∀ y ∈ (zhaoTableFourPush x (u :: rest)).1, y ≤ b
    by_cases h : rest.any (fun t => decide ((x<u ∧ u<t) ∨ (t<u ∧ u<x))) = true
    · have hu : u ≤ b := by
        by_contra! hu
        have ht := monotone_pop_high_leads_to_231 (input := input) (stack := stack) hu h
        rw [ht] at hsorted
        contradiction
      rcases he : zhaoTableFourPush x rest with ⟨p,s⟩
      have hout : zhaoTableFourStackSort (x :: input) (u :: rest) =
          u :: zhaoTableFourStackSort (x :: input) rest := by
        simp only [zhaoTableFourStackSort, zhaoTableFourPush, ite_eq_left h, he, List.cons_append]
      rw [hout, zhaoTableFourContains231, Bool.or_eq_false_iff] at hsorted
      have hsort' := hsorted.2
      rw [zhaoTableFourPush, ite_eq_left h, he]
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hu
      · apply ih hsort' y
        change y ∈ (zhaoTableFourPush x rest).1
        simpa only [he] using hmem
    · rw [zhaoTableFourPush, ite_eq_right h]
      simp


def monotoneTrace : List ℕ → List ℕ → List ℕ × List ℕ
  | [], stack => ([], stack)
  | x :: input, stack =>
    let pushed := zhaoTableFourPush x stack
    let suffix := monotoneTrace input pushed.2
    (pushed.1 ++ suffix.1, suffix.2)

theorem monotone_trace_output (input stack : List ℕ) :
    zhaoTableFourStackSort input stack =
      (monotoneTrace input stack).1 ++ (monotoneTrace input stack).2 := by
  induction input generalizing stack with
  | nil => rfl
  | cons x input ih =>
    rcases he : zhaoTableFourPush x stack with ⟨p,s⟩
    simp only [zhaoTableFourStackSort, monotoneTrace, he, List.append_assoc, ih]

private theorem contains231_tail_false {p s : List ℕ}
    (hs : zhaoTableFourContains231 (p ++ s) = false) :
    zhaoTableFourContains231 s = false := by
  induction p with
  | nil => exact hs
  | cons x p ih =>
    simp only [List.cons_append, zhaoTableFourContains231, Bool.or_eq_false_iff] at hs
    exact ih hs.2

theorem monotone_trace_popped_le_bottom_of_sortable {b : ℕ} {input stack : List ℕ}
    (hs : zhaoTableFourContains231 (zhaoTableFourStackSort input (stack ++ [b])) = false) :
    ∀ y ∈ (monotoneTrace input (stack ++ [b])).1, y ≤ b := by
  induction input generalizing stack with
  | nil => simp [monotoneTrace]
  | cons x input ih =>
    have hpush := monotone_popped_le_bottom_of_sortable hs
    obtain ⟨saved,hkeep⟩ := monotone_push_preserves_bottom x stack b
    rcases he : zhaoTableFourPush x (stack ++ [b]) with ⟨p,s⟩
    simp only [he] at hpush hkeep
    simp only [zhaoTableFourStackSort, he, hkeep] at hs
    have hs' := contains231_tail_false hs
    simp only [monotoneTrace, he, hkeep, List.mem_append]
    intro y h
    exact h.elim (hpush y) (ih hs' y)


def validMonotoneStack : List ℕ → Prop
  | a :: b :: rest =>
      (∀ c ∈ rest, ¬ ((a < b ∧ b < c) ∨ (c < b ∧ b < a))) ∧ validMonotoneStack (b :: rest)
  | _ => True

private theorem valid_stack_tail {a : ℕ} {stack : List ℕ}
    (h : validMonotoneStack (a :: stack)) : validMonotoneStack stack := by
  cases stack with
  | nil => trivial
  | cons b rest => exact h.2

theorem monotone_valid_stack_after_push (x : ℕ) (stack : List ℕ)
    (hvalid : validMonotoneStack stack) : validMonotoneStack (zhaoTableFourPush x stack).2 := by
  induction stack with
  | nil => trivial
  | cons u stack ih =>
    by_cases h : stack.any (fun t => decide ((x<u ∧ u<t) ∨ (t<u ∧ u<x))) = true
    · rcases he : zhaoTableFourPush x stack with ⟨p,s⟩
      rw [zhaoTableFourPush, ite_eq_left h, he]
      exact he ▸ ih (valid_stack_tail hvalid)
    · rw [zhaoTableFourPush, ite_eq_right h]
      change (∀ c ∈ stack, ¬ ((x<u ∧ u<c) ∨ (c<u ∧ u<x))) ∧ validMonotoneStack (u :: stack)
      refine ⟨fun c hc hmon => h ?_, hvalid⟩
      exact List.any_eq_true.mpr ⟨c,hc,by simpa using hmon⟩

theorem monotone_trace_drain_valid (input stack : List ℕ)
    (hs : validMonotoneStack stack) : validMonotoneStack (monotoneTrace input stack).2 := by
  induction input generalizing stack with
  | nil => exact hs
  | cons x input ih =>
    exact ih _ (monotone_valid_stack_after_push x stack hs)

/- When the first letter is maximal, sortable output decreases before the bottom letter. -/

private theorem no231_sublist {u v : List ℕ} (h : u.Sublist v)
    (hv : zhaoTableFourContains231 v = false) :
    zhaoTableFourContains231 u = false := by
  cases hu : zhaoTableFourContains231 u with
  | false => rfl
  | true =>
    obtain ⟨a,b,c,hs,hca,hab⟩ := (monotone_contains231_iff_sublist _).mp hu
    have hc := (monotone_contains231_iff_sublist _).mpr ⟨a,b,c,hs.trans h,hca,hab⟩
    rw [hv] at hc
    contradiction

private theorem sorted_stack_low {b : ℕ} {s : List ℕ}
    (hnodup : (s ++ [b]).Nodup) (hlow : ∀ x ∈ s, x < b)
    (hv : validMonotoneStack (s ++ [b])) : s.Pairwise (· > ·) := by
  induction s with
  | nil => simp
  | cons x s ih =>
    change (x :: (s ++ [b])).Nodup at hnodup
    have ht := List.nodup_cons.mp hnodup
    have hs : s.Pairwise (· > ·) := by
      apply ih ht.2 (fun y hy => hlow y (.tail x hy))
      cases s with
      | nil => trivial
      | cons y tail =>
        change validMonotoneStack (x :: y :: (tail ++ [b])) at hv
        exact hv.2
    rw [List.pairwise_cons]
    refine ⟨?_, hs⟩
    cases s with
    | nil => simp
    | cons y tail =>
      change validMonotoneStack (x :: y :: (tail ++ [b])) at hv
      have hxy : y < x := by
        have h := hv.1 b (by simp)
        have hyb := hlow y (by simp)
        have hneq : x ≠ y := by
          intro he
          exact ht.1 (by simp [he])
        omega
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact lt_trans ((List.pairwise_cons.mp hs).1 z hz) hxy

private theorem pop_output_eq {x y : ℕ} {rest input : List ℕ}
    (hpop : rest.any (fun t => decide ((x < y ∧ y < t) ∨ (t < y ∧ y < x))) = true) :
    zhaoTableFourStackSort (x :: input) (y :: rest) =
      y :: zhaoTableFourStackSort (x :: input) rest := by
  rcases h : zhaoTableFourPush x rest with ⟨p,s⟩
  simp only [zhaoTableFourStackSort, zhaoTableFourPush, ite_eq_left hpop, h, List.cons_append]

private theorem descending_pair_sublist {u : List ℕ} {z t : ℕ}
    (h : u.Pairwise (· > ·)) (hz : z ∈ u) (ht : t ∈ u) (hlt : t < z) :
    [z,t].Sublist u := by
  induction h with
  | nil => simp at hz
  | @cons a tail ha _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · have hm : t ∈ tail := (List.mem_cons.mp ht).resolve_left (by omega)
      exact (List.singleton_sublist.mpr hm).cons_cons z
    · have hm : t ∈ tail := by
        apply (List.mem_cons.mp ht).resolve_left
        intro he
        have hab := ha z hz
        omega
      exact (ih hz hm).cons a

theorem monotone_low_avoider_decreases (input stack : List ℕ) (b : ℕ)
    (hx : (input ++ stack ++ [b]).Nodup)
    (hlo : ∀ x ∈ input ++ stack, x < b)
    (hvalid : validMonotoneStack (stack ++ [b]))
    (havoid : zhaoTableFourContains231 (zhaoTableFourStackSort input (stack ++ [b])) = false) :
    ∃ output, zhaoTableFourStackSort input (stack ++ [b]) = output ++ [b] ∧
      output.Pairwise (· > ·) := by
  induction input generalizing stack with
  | nil => exact ⟨stack, rfl, sorted_stack_low hx hlo hvalid⟩
  | cons x input ih =>
    induction stack with
    | nil =>
      have hout : zhaoTableFourStackSort (x :: input) [b] =
          zhaoTableFourStackSort input ([x] ++ [b]) := by
        simp [zhaoTableFourStackSort, zhaoTableFourPush]
      simp only [List.append_nil] at hx hlo
      simp only [List.nil_append] at havoid ⊢
      rw [hout] at havoid ⊢
      have hp : ((x :: input) ++ [b]).Perm (input ++ [x] ++ [b]) := by
        simpa only [List.append_assoc, List.cons_append] using
          (show (x :: input).Perm (input ++ [x]) from
            List.perm_cons_append_cons x (by simp)).append_right [b]
      exact ih [x] (hp.nodup_iff.mp hx)
        (fun z hz => hlo z ((show (x :: input).Perm (input ++ [x]) from
          List.perm_cons_append_cons x (by simp)).mem_iff.mpr hz))
        (by simp [validMonotoneStack]) havoid
    | cons y stack sh =>
      let rest := stack ++ [b]
      have hinv : ((x :: input) ++ stack ++ [b]).Nodup :=
        hx.sublist (by
          simpa only [List.append_assoc, List.cons_append] using
            (List.Sublist.cons y (.refl rest)).append_left (x :: input))
      have hsmall : ∀ z ∈ (x :: input) ++ stack, z < b := fun z hz =>
        hlo z ((List.Sublist.cons y (.refl stack)).append_left (x :: input) |>.subset hz)
      have hvalid' : validMonotoneStack rest := by
        cases stack with
        | nil => trivial
        | cons a ts => exact hvalid.2
      by_cases hp : rest.any (fun t => decide ((x < y ∧ y < t) ∨ (t < y ∧ y < x))) = true
      · rw [List.cons_append, pop_output_eq hp] at havoid ⊢
        have hsort := no231_sublist (List.Sublist.cons y (.refl _)) havoid
        obtain ⟨u, hu, hdesc⟩ := sh hinv hsmall hvalid' hsort
        refine ⟨y :: u, by rw [hu]; rfl, ?_⟩
        rw [List.pairwise_cons]
        refine ⟨?_, hdesc⟩
        have hylt : y < b := hlo y (by simp)
        have hperm := monotone_process_perm (x :: input) rest
        rw [hu] at hperm
        have hminor : ∃ t ∈ u, t < y := by
          obtain ⟨t, ht, hc⟩ := List.any_eq_true.mp hp
          rcases (of_decide_eq_true hc :
            (x < y ∧ y < t) ∨ (t < y ∧ y < x)) with ⟨hxy,_⟩ | ⟨hty,_⟩
          · have hm := hperm.mem_iff.mp (show x ∈ (x :: input) ++ rest from by simp)
            exact ⟨x,(List.mem_append.mp hm).resolve_right (by simp; omega),hxy⟩
          · have hm := hperm.mem_iff.mp (List.mem_append_right (x :: input) ht)
            exact ⟨t,(List.mem_append.mp hm).resolve_right (by simp; omega),hty⟩
        have hneq : y ∉ u := by
          intro hm
          have hy' := hperm.mem_iff.mpr (List.mem_append_left [b] hm)
          have hfull : (y :: ((x :: input) ++ rest)).Nodup := by
            have he : (((x :: input) ++ [y]) ++ rest).Nodup := by
              simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, rest] using hx
            have hmove : (y :: ((x :: input) ++ rest)).Perm (((x :: input) ++ [y]) ++ rest) := by
              simpa only [List.append_assoc, List.cons_append] using
                (show (y :: x :: input).Perm ((x :: input) ++ [y]) from
                  List.perm_cons_append_cons y (by simp)).append_right rest
            exact hmove.nodup_iff.mpr he
          exact (List.nodup_cons.mp hfull).1 hy'
        intro z hz
        by_contra! hn
        have hzy : y < z := by
          have hne : y ≠ z := fun he => hneq (he ▸ hz)
          omega
        obtain ⟨t, ht, hty⟩ := hminor
        have hsub := descending_pair_sublist hdesc hz ht (lt_trans hty hzy)
        have hpatt := (monotone_contains231_iff_sublist (y :: (u ++ [b]))).mpr
          ⟨y,z,t,(hsub.trans (List.sublist_append_left _ _)).cons_cons y,hty,hzy⟩
        rw [hu, hpatt] at havoid
        contradiction
      · have hout : zhaoTableFourStackSort (x :: input) ((y :: stack) ++ [b]) =
            zhaoTableFourStackSort input ((x :: y :: stack) ++ [b]) := by
          change zhaoTableFourStackSort (x :: input) (y :: rest) =
            zhaoTableFourStackSort input (x :: y :: rest)
          simp only [zhaoTableFourStackSort, zhaoTableFourPush, ite_eq_right hp, List.nil_append]
        rw [hout] at havoid ⊢
        have hp' : ((x :: input) ++ (y :: stack) ++ [b]).Perm
            (input ++ (x :: y :: stack) ++ [b]) :=
          (List.perm_cons_append_cons x (.refl (input ++ (y :: stack)))).append_right [b]
        have hover : (input ++ (x :: y :: stack)).Perm ((x :: input) ++ (y :: stack)) :=
          (List.perm_cons_append_cons x (.refl (input ++ (y :: stack)))).symm
        refine ih _ (hp'.nodup_iff.mp hx) (fun z hz => hlo z (hover.mem_iff.mp hz)) ?_ havoid
        convert monotone_valid_stack_after_push x (y :: rest) hvalid using 1
        change x :: y :: rest = (zhaoTableFourPush x (y :: rest)).2
        rw [zhaoTableFourPush, ite_eq_right hp]

/- Splitting at the smallest letter gives the all-low recurrence. -/

theorem monotone_trace_append (u v stack : List ℕ) :
    zhaoTableFourStackSort (u ++ v) stack =
      (monotoneTrace u stack).1 ++ zhaoTableFourStackSort v (monotoneTrace u stack).2 := by
  induction u generalizing stack with
  | nil => simp [monotoneTrace]
  | cons x u ih =>
    rcases h : zhaoTableFourPush x stack with ⟨p,s⟩
    simp only [List.cons_append, monotoneTrace, zhaoTableFourStackSort, h, List.append_assoc, ih]

theorem monotone_minimum_flush (m b : ℕ) (stack : List ℕ)
    (h : ∀ x ∈ stack, m < x ∧ x < b) :
    zhaoTableFourPush m (stack ++ [b]) = (stack, [m,b]) := by
  induction stack with
  | nil => rfl
  | cons y stack ih =>
    have hp : (stack ++ [b]).any (fun t => decide ((m < y ∧ y < t) ∨ (t < y ∧ y < m))) = true :=
      List.any_eq_true.mpr ⟨b, by simp, decide_eq_true (Or.inl (h y (by simp)))⟩
    have hi := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.cons_append, zhaoTableFourPush, ite_eq_left hp, hi]

private theorem push_above_bottom_pair {m x b : ℕ} (mx : m < x) (xb : x < b) :
    zhaoTableFourPush x [m,b] = ([], [x,m,b]) := by
  have hp : [b].any (fun t => decide ((x < m ∧ m < t) ∨ (t < m ∧ m < x))) ≠ true := by
    simp
    omega
  rw [zhaoTableFourPush, ite_eq_right hp]

private theorem replace_above_bottom_pair {m x y b : ℕ}
    (mx : m < x) (xb : x < b) (my : m < y) (yb : y < b) (hxy : x ≠ y) :
    zhaoTableFourPush x [y,m,b] = ([y], [x,m,b]) := by
  have hp : [m,b].any (fun t => decide ((x < y ∧ y < t) ∨ (t < y ∧ y < x))) = true := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact List.any_eq_true.mpr ⟨b,by simp,decide_eq_true (Or.inl ⟨h,yb⟩)⟩
    · exact List.any_eq_true.mpr ⟨m,by simp,decide_eq_true (Or.inr ⟨my,h⟩)⟩
  rw [zhaoTableFourPush, ite_eq_left hp, push_above_bottom_pair mx xb]

private theorem process_above_bottom_pair_aux (m b : ℕ) (suffix : List ℕ)
    (y : ℕ) (hn : (y :: suffix).Nodup) (h : ∀ x ∈ y :: suffix, m < x ∧ x < b) :
    zhaoTableFourStackSort suffix [y,m,b] = (y :: suffix) ++ [m,b] := by
  induction suffix generalizing y with
  | nil => rfl
  | cons x suffix ih =>
    have hx := h x (by simp)
    have hy := h y (by simp)
    have hnt := List.nodup_cons.mp hn
    have hxy : x ≠ y := by
      intro he
      exact hnt.1 (by simp [he])
    have hnext := ih x hnt.2 (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [zhaoTableFourStackSort, replace_above_bottom_pair hx.1 hx.2 hy.1 hy.2 hxy]
    change y :: zhaoTableFourStackSort suffix [x,m,b] = _
    rw [hnext]
    rfl

theorem monotone_process_above_bottom_pair (m b : ℕ) (suffix : List ℕ)
    (hn : suffix.Nodup) (h : ∀ x ∈ suffix, m < x ∧ x < b) :
    zhaoTableFourStackSort suffix [m,b] = suffix ++ [m,b] := by
  cases suffix with
  | nil => rfl
  | cons x suffix =>
    have hx := h x (by simp)
    rw [zhaoTableFourStackSort, push_above_bottom_pair hx.1 hx.2]
    exact process_above_bottom_pair_aux m b suffix x hn h

theorem monotone_trace_drain_preserves_bottom (input stack : List ℕ) (b : ℕ) :
    ∃ tail, (monotoneTrace input (stack ++ [b])).2 = tail ++ [b] := by
  induction input generalizing stack with
  | nil => exact ⟨stack,rfl⟩
  | cons x input ih =>
    obtain ⟨saved,hs⟩ := monotone_push_preserves_bottom x stack b
    rcases he : zhaoTableFourPush x (stack ++ [b]) with ⟨p,s⟩
    simp only [he] at hs
    simp only [monotoneTrace, he, hs, ih]

theorem monotone_low_split_at_min (m b : ℕ) (u v : List ℕ)
    (hleft : ∀ x ∈ u, m < x ∧ x < b)
    (hright : ∀ x ∈ v, m < x ∧ x < b) (hu : u.Nodup) (hn : v.Nodup) :
    ∃ o, zhaoTableFourStackSort u [b] = o ++ [b] ∧
      zhaoTableFourStackSort (u ++ m :: v) [b] = o ++ v ++ [m,b] := by
  obtain ⟨t,hstack'⟩ := monotone_trace_drain_preserves_bottom u [] b
  have hstack : t ++ [b] = (monotoneTrace u [b]).2 := hstack'.symm
  have hlow : ∀ x ∈ t, m < x ∧ x < b := by
    intro x hx
    have hp := monotone_process_perm u [b]
    rw [monotone_trace_output, ← hstack, ← List.append_assoc] at hp
    have hnodupBottom : x ≠ b := by
      by_contra he
      subst x
      have hbn : b ∉ u := fun hb => (Nat.lt_irrefl b) (hleft b hb).2
      have hnd : (u ++ [b]).Nodup := by
        have hp : (b :: u).Perm (u ++ [b]) := List.perm_cons_append_cons b (by simp)
        exact hp.nodup_iff.mp (List.nodup_cons.mpr ⟨hbn,hu⟩)
      have hout := hp.nodup_iff.mp hnd
      have ht : (t ++ [b]).Nodup := hout.sublist (by
        rw [List.append_assoc]
        exact List.sublist_append_right _ _)
      have hperm : (b :: t).Perm (t ++ [b]) := List.perm_cons_append_cons b (by simp)
      exact (List.nodup_cons.mp (hperm.nodup_iff.mpr ht)).1 hx
    exact hleft x ((List.mem_append.mp (hp.mem_iff.mpr (by simp [hx]))).resolve_right (by simpa))
  refine ⟨(monotoneTrace u [b]).1 ++ t, ?_, ?_⟩
  · rw [monotone_trace_output, ← hstack, List.append_assoc]
  · rw [monotone_trace_append, ← hstack, zhaoTableFourStackSort, monotone_minimum_flush m b t hlow]
    change (monotoneTrace u [b]).1 ++ (t ++ zhaoTableFourStackSort v [m,b]) = _
    rw [monotone_process_above_bottom_pair m b v hn hright]
    simp only [List.append_assoc]

theorem monotone_no231_of_descending_append_last (u : List ℕ) (b : ℕ)
    (hd : u.Pairwise (· > ·)) :
    zhaoTableFourContains231 (u ++ [b]) = false := by
  cases he : zhaoTableFourContains231 (u ++ [b]) with
  | false => rfl
  | true =>
    obtain ⟨x,y,z,hsub,_,hxy⟩ := (monotone_contains231_iff_sublist _).mp he
    obtain ⟨l,r,hlr,hl,hr⟩ := List.sublist_append_iff.mp hsub
    have hpair : [x,y].Sublist l := by
      have hn := hr.length_le
      cases r with
      | nil =>
        simp at hlr
        rw [← hlr]
        exact List.sublist_append_left [x,y] [z]
      | cons a tail =>
        cases tail with
        | nil =>
          cases l with
          | nil => simp at hlr
          | cons p l =>
            cases l with
            | nil => simp at hlr
            | cons q l =>
              cases l with
              | nil => simp_all
              | cons t l =>
                have hlen := congrArg List.length hlr
                simp at hlen
        | cons _ _ => simp at hn
    have hgt := hd.forall_sublist (hpair.trans hl)
    omega

theorem monotone_low_sortable_iff_split (m b : ℕ) (u v : List ℕ)
    (hnd : (u ++ (m :: v) ++ [b]).Nodup)
    (hleft : ∀ x ∈ u, m < x ∧ x < b)
    (hright : ∀ x ∈ v, m < x ∧ x < b)
    (hmb : m < b) :
    zhaoTableFourContains231 (zhaoTableFourStackSort (u ++ m :: v) [b]) = false ↔
      zhaoTableFourContains231 (zhaoTableFourStackSort u [b]) = false ∧
        v.Pairwise (· > ·) ∧ (∀ x ∈ u, ∀ y ∈ v, y < x) := by
  have hnd' : (u ++ m :: (v ++ [b])).Nodup := by
    simpa only [List.append_assoc, List.cons_append] using hnd
  have hnU : u.Nodup := hnd'.sublist (List.sublist_append_left _ _)
  have hnV : v.Nodup := hnd'.sublist (by
    exact ((List.sublist_append_left v [b]).cons m).trans (List.sublist_append_right _ _))
  obtain ⟨o,ho,hwhole⟩ := monotone_low_split_at_min m b u v hleft hright hnU hnV
  have hop := monotone_process_perm u [b]
  rw [ho] at hop
  have hperm : u.Perm o := (List.perm_append_right_iff (l := [b])).mp hop
  have hndU : (u ++ [b]).Nodup := hnd'.sublist (by
    apply List.Sublist.append (.refl u)
    exact (List.sublist_append_right v [b]).cons m)
  constructor
  · intro h
    have hx : ((u ++ m :: v) ++ [] ++ [b]).Nodup := by
      simpa only [List.append_nil, List.append_assoc, List.cons_append] using hnd
    have hlo : ∀ x ∈ (u ++ m :: v) ++ [], x < b := by
      intro x hx
      simp only [List.append_nil, List.mem_append, List.mem_cons] at hx
      exact hx.elim (fun hx => (hleft x hx).2)
        (fun hy => hy.elim (fun he => he.symm ▸ hmb) (fun hz => (hright x hz).2))
    obtain ⟨w,hw,hd⟩ := monotone_low_avoider_decreases (u ++ m :: v) [] b hx hlo trivial h
    simp only [List.nil_append] at hw
    have he : w = (o ++ v) ++ [m] := by
      apply List.append_inj_left' (t₁ := [b]) (t₂ := [b]) _ rfl
      rw [← hw, hwhole]
      simp [List.append_assoc]
    rw [he] at hd
    have hpair := List.pairwise_append.mp ((List.pairwise_append.mp hd).1)
    refine ⟨ho ▸ monotone_no231_of_descending_append_last o b hpair.1, hpair.2.1, ?_⟩
    exact fun x hx y hy => hpair.2.2 x (hperm.mem_iff.mp hx) y hy
  · rintro ⟨h, hv, huv⟩
    have hloU : ∀ x ∈ u ++ [], x < b := fun x hx => (hleft x (by simpa using hx)).2
    obtain ⟨w,hw,hd⟩ := monotone_low_avoider_decreases u [] b
      (by simpa using hndU) hloU trivial h
    simp only [List.nil_append] at hw
    have he : w = o := List.append_inj_left' (hw.symm.trans ho) rfl
    subst w
    have hd' : ((o ++ v) ++ [m]).Pairwise (· > ·) := by
      apply List.pairwise_append.mpr
      refine ⟨List.pairwise_append.mpr ⟨hd,hv,?_⟩, by simp, ?_⟩
      · exact fun x hx y hy => huv x (hperm.mem_iff.mpr hx) y hy
      · intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst y
        exact (List.mem_append.mp hx).elim
          (fun hm => (hleft x (hperm.mem_iff.mpr hm)).1) (fun hm => (hright x hm).1)
    rw [hwhole]
    simpa only [List.append_assoc, List.singleton_append] using
      monotone_no231_of_descending_append_last ((o ++ v) ++ [m]) b hd'

/- A future high letter prevents a pop in a sortable input. -/

private theorem avoid_suffix {p u : List ℕ}
    (h : zhaoTableFourContains231 (p ++ u) = false) :
    zhaoTableFourContains231 u = false := by
  induction p with
  | nil => exact h
  | cons x p ih =>
    simp only [List.cons_append,zhaoTableFourContains231,Bool.or_eq_false_iff] at h
    exact ih h.2

private def highLetters (b : ℕ) (u : List ℕ) : List ℕ :=
  u.filter (fun z => decide (b < z))

private theorem highLetters_append (b : ℕ) (u v : List ℕ) :
    highLetters b (u ++ v) = highLetters b u ++ highLetters b v :=
  List.filter_append u v

private theorem no_high_in_pops {b : ℕ} {p : List ℕ} (h : ∀ y ∈ p, y ≤ b) :
    highLetters b p = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  simp [Nat.not_lt.mpr (h x hx)]

theorem monotone_high_output (b : ℕ) (input stack : List ℕ)
    (h : zhaoTableFourContains231 (zhaoTableFourStackSort input (stack ++ [b])) = false) :
    highLetters b (zhaoTableFourStackSort input (stack ++ [b])) =
      (highLetters b input).reverse ++ highLetters b stack := by
  induction input generalizing stack with
  | nil => simp [zhaoTableFourStackSort, highLetters, List.filter_append]
  | cons x input ih =>
    have hp := no_high_in_pops (monotone_popped_le_bottom_of_sortable h)
    obtain ⟨kept,hq,hkeep⟩ := push_splits x (stack ++ [b])
    obtain ⟨s,hs⟩ := monotone_push_preserves_bottom x stack b
    rcases he : zhaoTableFourPush x (stack ++ [b]) with ⟨p,newStack⟩
    simp only [he] at hp hq hkeep hs
    have horig : highLetters b (stack ++ [b]) = highLetters b stack := by
      simp [highLetters,List.filter_append]
    have hkept : highLetters b kept = highLetters b stack := by
      rw [hq, highLetters_append, hp, List.nil_append] at horig
      exact horig
    rw [zhaoTableFourStackSort, he] at h ⊢
    change zhaoTableFourContains231 (p ++ zhaoTableFourStackSort input newStack) = false at h
    change highLetters b (p ++ zhaoTableFourStackSort input newStack) = _
    rw [hs]
    have hnew : highLetters b (s ++ [b]) = highLetters b (x :: kept) := by rw [← hs, hkeep]
    have hnew' : highLetters b s = highLetters b (x :: kept) := by
      simpa only [highLetters, List.filter_append, List.filter_cons, Nat.lt_irrefl, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil] using hnew
    have hrec := ih s (hs ▸ avoid_suffix h)
    rw [highLetters_append, hp, List.nil_append, hrec, hnew']
    have hcons (u : List ℕ) : highLetters b (x :: u) =
          if b < x then x :: highLetters b u else highLetters b u := by
      by_cases hx : b < x <;> simp [highLetters, hx]
    rw [hcons input, hcons kept, hkept]
    split <;> simp [List.reverse_cons,List.append_assoc]

private theorem no231_above_last (b : ℕ) (u : List ℕ)
    (hn : u.Nodup) (h : zhaoTableFourContains231 (u ++ [b]) = false) :
    (highLetters b u).Pairwise (· > ·) := by
  apply List.pairwise_of_forall_sublist
  intro x y hxy
  have hm : x ∈ highLetters b u := hxy.subset (by simp)
  have hbx : b < x := of_decide_eq_true (List.mem_filter.mp hm).2
  have hs := hxy.trans (List.filter_sublist (p := fun z => decide (b < z)) (l := u))
  have hne : x ≠ y := by simpa using hn.sublist hs
  by_contra! hy
  have hlt : x < y := by omega
  have htriple : [x,y,b].Sublist (u ++ [b]) := hs.append (.refl [b])
  have htrue := (monotone_contains231_iff_sublist _).mpr ⟨x,y,b,htriple,hbx,hlt⟩
  rw [h] at htrue
  contradiction

theorem monotone_sortable_input_high_increasing (b : ℕ) (input : List ℕ)
    (hn : (input ++ [b]).Nodup)
    (h : zhaoTableFourContains231 (zhaoTableFourStackSort input [b]) = false) :
    (highLetters b input).Pairwise (· < ·) := by
  obtain ⟨u, hu⟩ := monotone_trace_drain_preserves_bottom input [] b
  let output := (monotoneTrace input [b]).1 ++ u
  have hout : zhaoTableFourStackSort input [b] = output ++ [b] := by
    simp only [List.nil_append] at hu
    simp only [monotone_trace_output, hu, output, List.append_assoc]
  have hnd : (output ++ [b]).Nodup := by
    rw [← hout]
    exact (monotone_process_perm input [b]).nodup_iff.mp hn
  have hdec := no231_above_last b output (hnd.sublist (List.sublist_append_left _ _)) (hout ▸ h)
  have hrev := monotone_high_output b input [] h
  simp only [List.nil_append, hout, highLetters, List.filter_append] at hrev
  simp at hrev
  change highLetters b output = (highLetters b input).reverse at hrev
  rw [hrev, List.pairwise_reverse] at hdec
  exact hdec


private theorem push_keeps_smaller (a x : ℕ) (s : List ℕ)
    (h : ∃ z ∈ x :: s, z < a) :
    ∃ z ∈ (zhaoTableFourPush x s).2, z < a := by
  induction s with
  | nil => exact h
  | cons y s ih =>
    by_cases he : s.any (fun t => decide ((x < y ∧ y < t) ∨ (t < y ∧ y < x))) = true
    · rcases hp : zhaoTableFourPush x s with ⟨p,s'⟩
      rw [zhaoTableFourPush, ite_eq_left he, hp]
      have h' : ∃ z ∈ x :: s, z < a := by
        obtain ⟨z,hz,hza⟩ := h
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨z,by simp,hza⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · obtain ⟨t,ht,hc⟩ := List.any_eq_true.mp he
          rcases (of_decide_eq_true hc :
            (x < z ∧ z < t) ∨ (t < z ∧ z < x)) with hlt | hlt
          · exact ⟨x,by simp,lt_trans hlt.1 hza⟩
          · exact ⟨t,List.mem_cons_of_mem _ ht,lt_trans hlt.1 hza⟩
        · exact ⟨z,List.mem_cons_of_mem _ hz,hza⟩
      simpa only [hp] using ih h'
    · rwa [zhaoTableFourPush, ite_eq_right he]

private theorem future_input_traps_smaller (a q : ℕ) (pre post stack : List ℕ)
    (haq : a < q) (hm : ∃ z ∈ stack, z < a) :
    ∃ z < a, [q,z].Sublist (zhaoTableFourStackSort (pre ++ q :: post) stack) := by
  induction pre generalizing stack with
  | nil =>
    have hs := push_keeps_smaller a q stack (by
      obtain ⟨z,hz,hza⟩ := hm
      exact ⟨z,List.mem_cons_of_mem _ hz,hza⟩)
    obtain ⟨kept,_,hsplit⟩ := push_splits q stack
    rcases hp : zhaoTableFourPush q stack with ⟨p,s⟩
    simp only [hp] at hs hsplit
    obtain ⟨z,hz,hza⟩ := hs
    have hz' : z ∈ kept := by
      rw [hsplit] at hz
      exact (List.mem_cons.mp hz).resolve_left (by omega)
    have hpair := (List.singleton_sublist.mpr hz').cons_cons q
    have hf := monotone_stack_sublist_of_output post s
    rw [← hsplit] at hpair
    refine ⟨z,hza,?_⟩
    simp only [List.nil_append,zhaoTableFourStackSort,hp]
    exact (hpair.trans hf).trans (List.sublist_append_right _ _)
  | cons x pre ih =>
    have hs := push_keeps_smaller a x stack (by
      obtain ⟨z,hz,hza⟩ := hm
      exact ⟨z,List.mem_cons_of_mem _ hz,hza⟩)
    rcases hp : zhaoTableFourPush x stack with ⟨p,s⟩
    simp only [hp] at hs
    obtain ⟨z,hza,hpair⟩ := ih s hs
    refine ⟨z,hza,?_⟩
    simp only [List.cons_append,zhaoTableFourStackSort,hp]
    exact hpair.trans (List.sublist_append_right _ _)

private theorem pop_forces_smaller_pending_or_active {a x : ℕ} {stack : List ℕ}
    (h : stack.any (fun t => decide ((x < a ∧ a < t) ∨ (t < a ∧ a < x))) = true) :
    ∃ z ∈ x :: stack, z < a := by
  obtain ⟨t,ht,hc⟩ := List.any_eq_true.mp h
  rcases (of_decide_eq_true hc :
    (x < a ∧ a < t) ∨ (t < a ∧ a < x)) with hlt | hlt
  · exact ⟨x,by simp,hlt.1⟩
  · exact ⟨t,List.mem_cons_of_mem _ ht,hlt.1⟩

theorem monotone_pop_dominates_remaining {x a : ℕ} {input stack : List ℕ}
    (hp : stack.any (fun t => decide ((x < a ∧ a < t) ∨ (t < a ∧ a < x))) = true)
    (ha : zhaoTableFourContains231 (zhaoTableFourStackSort (x :: input) (a :: stack)) = false) :
    ∀ z ∈ x :: input, z ≤ a := by
  by_contra! hh
  obtain ⟨q,hq,haq⟩ := hh
  have hs := pop_forces_smaller_pending_or_active hp
  rcases hp' : zhaoTableFourPush x stack with ⟨p,s⟩
  have hout : zhaoTableFourStackSort (x :: input) (a :: stack) =
      a :: (p ++ zhaoTableFourStackSort input s) := by
    simp only [zhaoTableFourPush, zhaoTableFourStackSort, ite_eq_left hp, hp', List.cons_append]
  have hpair : ∃ z < a, [q,z].Sublist (p ++ zhaoTableFourStackSort input s) := by
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨kept,_,hk⟩ := push_splits q stack
      have hw := push_keeps_smaller a q stack hs
      rw [hp'] at hk hw
      change s = q :: kept at hk
      obtain ⟨z,hz,hza⟩ := hw
      have hz' : z ∈ kept := by
        rw [hk] at hz
        exact (List.mem_cons.mp hz).resolve_left (by omega)
      have hsub := monotone_stack_sublist_of_output input s
      have hpair := (List.singleton_sublist.mpr hz').cons_cons q
      rw [← hk] at hpair
      exact ⟨z,hza,List.sublist_append_of_sublist_right (hpair.trans hsub)⟩
    · obtain ⟨pre,post,rfl⟩ := List.append_of_mem hq
      have hw := push_keeps_smaller a x stack hs
      simp only [hp'] at hw
      obtain ⟨z,hza,hsub⟩ := future_input_traps_smaller a q pre post s haq hw
      exact ⟨z,hza,List.sublist_append_of_sublist_right hsub⟩
  obtain ⟨z,hza,hz⟩ := hpair
  have htrue := (monotone_contains231_iff_sublist
    (a :: (p ++ zhaoTableFourStackSort input s))).mpr ⟨a,q,z,hz.cons_cons a,hza,haq⟩
  rw [hout, htrue] at ha
  contradiction

theorem monotone_pops_empty_with_pending_high {b x : ℕ} {s input : List ℕ}
    (hhigh : ∃ q ∈ x :: input, b < q)
    (ha : zhaoTableFourContains231 (zhaoTableFourStackSort (x :: input) (s ++ [b])) = false) :
    (zhaoTableFourPush x (s ++ [b])).1 = [] := by
  cases s with
  | nil => rfl
  | cons a s =>
    let t := s ++ [b]
    change zhaoTableFourContains231 (zhaoTableFourStackSort (x :: input) (a :: t)) = false at ha
    change (zhaoTableFourPush x (a :: t)).1 = []
    by_cases hp : t.any (fun z => decide ((x < a ∧ a < z) ∨ (z < a ∧ a < x))) = true
    · have hle := monotone_popped_le_bottom_of_sortable (b := b) (stack := a :: s) ha a (by
        change a ∈ (zhaoTableFourPush x (a :: t)).1
        rcases he : zhaoTableFourPush x t with ⟨p,s'⟩
        rw [zhaoTableFourPush, ite_eq_left hp, he]
        simp)
      obtain ⟨q,hq,hbq⟩ := hhigh
      have hqa := monotone_pop_dominates_remaining hp ha q hq
      omega
    · rw [zhaoTableFourPush, ite_eq_right hp]


private theorem push_without_pops {x : ℕ} {s : List ℕ}
    (hp : (zhaoTableFourPush x s).1 = []) :
    zhaoTableFourPush x s = ([], x :: s) := by
  obtain ⟨kept, hk, hs⟩ := push_splits x s
  rw [hp, List.nil_append] at hk
  exact Prod.ext hp (hk.symm ▸ hs)

theorem monotone_no_pop_through_high (b q : ℕ) (pre post stack : List ℕ)
    (hbq : b < q)
    (ha : zhaoTableFourContains231 (zhaoTableFourStackSort (pre ++ q :: post) (stack ++ [b])) = false)
    (hv : validMonotoneStack (stack ++ [b])) :
    zhaoTableFourStackSort (pre ++ q :: post) (stack ++ [b]) =
      zhaoTableFourStackSort post ((q :: pre.reverse ++ stack) ++ [b]) ∧
    validMonotoneStack ((q :: pre.reverse ++ stack) ++ [b]) := by
  induction pre generalizing stack with
  | nil =>
    simp only [List.nil_append, List.reverse_nil] at ha ⊢
    have hn := push_without_pops (monotone_pops_empty_with_pending_high
      (b := b) (x := q) (s := stack) (input := post) ⟨q,by simp,hbq⟩ ha)
    constructor
    · rw [zhaoTableFourStackSort, hn]
      rfl
    · have hh := monotone_valid_stack_after_push q _ hv
      rwa [hn] at hh
  | cons x pre ih =>
    simp only [List.cons_append] at ha ⊢
    have hq : q ∈ x :: (pre ++ q :: post) := by simp
    have hn := push_without_pops (monotone_pops_empty_with_pending_high
      (b := b) (x := x) (s := stack) (input := pre ++ q :: post) ⟨q,hq,hbq⟩ ha)
    have hv' : validMonotoneStack ((x :: stack) ++ [b]) := by
      have hh := monotone_valid_stack_after_push x _ hv
      rwa [hn] at hh
    have hout : zhaoTableFourStackSort (x :: (pre ++ q :: post)) (stack ++ [b]) =
        zhaoTableFourStackSort (pre ++ q :: post) ((x :: stack) ++ [b]) := by
      rw [zhaoTableFourStackSort, hn]
      rfl
    rw [hout] at ha ⊢
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      ih (x :: stack) ha hv'

theorem monotone_high_tail_persists (b q : ℕ) (input top tail : List ℕ)
    (hbq : b < q)
    (ha : zhaoTableFourContains231
      (zhaoTableFourStackSort input ((top ++ q :: tail) ++ [b])) = false) :
    ∃ rest, zhaoTableFourStackSort input ((top ++ q :: tail) ++ [b]) =
      rest ++ q :: (tail ++ [b]) ∧ (input ++ top).Perm rest := by
  induction input generalizing top with
  | nil => exact ⟨top, by simp [zhaoTableFourStackSort,List.append_assoc,List.cons_append],
      by simp⟩
  | cons x input ih =>
    let savedTail := q :: (tail ++ [b])
    have hb : (top ++ q :: tail) ++ [b] = top ++ savedTail := by simp [savedTail,List.append_assoc]
    have hnot : q ∉ (zhaoTableFourPush x (top ++ savedTail)).1 := by
      rw [← hb]
      intro hmem
      have hle := monotone_popped_le_bottom_of_sortable ha _ hmem
      omega
    obtain ⟨keep,hp,hs⟩ := push_splits x (top ++ savedTail)
    rcases he : zhaoTableFourPush x (top ++ savedTail) with ⟨p,s⟩
    simp only [he] at hnot hp hs
    have hsplit : ∃ u, top = p ++ u ∧ keep = u ++ savedTail := by
      clear ha ih he hs hb
      induction p generalizing top with
      | nil => exact ⟨top, rfl, by simpa using hp.symm⟩
      | cons a p ip =>
        cases top with
        | nil =>
          have hqa : q = a := by
            have hh : q :: (tail ++ [b]) = a :: (p ++ keep) := hp
            exact (List.cons.inj hh).1
          exact False.elim (hnot (by simp [hqa]))
        | cons z top =>
          have hp' : z :: (top ++ savedTail) = a :: (p ++ keep) := hp
          obtain ⟨hza,hp'⟩ := List.cons.inj hp'
          obtain ⟨u,hu,hk⟩ := ip top (fun hq => hnot (List.mem_cons_of_mem _ hq)) hp'
          exact ⟨u,by rw [hu,hza]; rfl,hk⟩
    obtain ⟨u,hu,hku⟩ := hsplit
    have hnew : s = ((x :: u) ++ q :: tail) ++ [b] := by
      rw [hs,hku]
      simp [savedTail,List.append_assoc]
    rw [hb,zhaoTableFourStackSort,he] at ha ⊢
    change zhaoTableFourContains231 (p ++ zhaoTableFourStackSort input s) = false at ha
    rw [hnew] at ha
    obtain ⟨rest,hout,hperm⟩ := ih (x :: u) (avoid_suffix ha)
    refine ⟨p ++ rest, ?_, ?_⟩
    · change p ++ zhaoTableFourStackSort input s = _
      rw [hnew,hout,List.append_assoc]
    · rw [hu]
      have hmove : ((x :: input) ++ (p ++ u)).Perm (p ++ (input ++ (x :: u))) := by
        have h₁ : ((x :: input) ++ (p ++ u)).Perm ((input ++ p) ++ (x :: u)) := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            (List.perm_cons_append_cons x (by simp : (input ++ p).Perm ((input ++ p) ++ []))).append_right u
        have h₂ : ((input ++ p) ++ (x :: u)).Perm ((p ++ input) ++ (x :: u)) :=
          List.perm_append_comm.append_right _
        exact h₁.trans (by simpa only [List.append_assoc] using h₂)
      exact hmove.trans (hperm.append_left p)


theorem monotone_high_pair_increases (b : ℕ) (input : List ℕ) {x y : ℕ}
    (hn : (input ++ [b]).Nodup)
    (ha : zhaoTableFourContains231 (zhaoTableFourStackSort input [b]) = false)
    (hx : b < x) (hy : b < y) (hxy : [x,y].Sublist input) : x < y := by
  apply (monotone_sortable_input_high_increasing b input hn ha).forall_sublist
  simpa [highLetters,hx,hy] using hxy.filter (fun z => decide (b < z))

/- The first two high letters force the position of the largest low letter. -/

private theorem valid_tail {x : ℕ} {s : List ℕ} (hv : validMonotoneStack (x :: s)) :
    validMonotoneStack s := by
  cases s with
  | nil => trivial
  | cons y s => exact hv.2

private theorem two_low_after_high_invalid {q a c b : ℕ} {s : List ℕ}
    (ha : a < b) (hc : c < b) (hq : b < q) (hne : a ≠ c) :
    ¬ validMonotoneStack (q :: a :: c :: (s ++ [b])) := by
  intro hv
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have ht := valid_tail hv
    exact ht.1 b (by simp) (Or.inl ⟨hlt,hc⟩)
  · exact hv.1 c (by simp) (Or.inr ⟨hlt,lt_trans ha hq⟩)

private theorem at_most_one_low_below_high (b q : ℕ) (u s : List ℕ)
    (hlo : ∀ x ∈ u, x < b) (hnd : u.Nodup) (hqb : b < q)
    (hv : validMonotoneStack ((q :: u ++ s) ++ [b])) :
    u = [] ∨ ∃ z, u = [z] := by
  cases u with
  | nil => exact Or.inl rfl
  | cons a u =>
    cases u with
    | nil => exact Or.inr ⟨a,rfl⟩
    | cons c u =>
      have hne : a ≠ c := by
        rintro rfl
        exact (List.nodup_cons.mp hnd).1 (by simp)
      exact False.elim (two_low_after_high_invalid (hlo a (by simp)) (hlo c (by simp)) hqb hne (s := u ++ s)
        (by simpa only [List.cons_append,List.append_assoc] using hv))

private theorem at_most_one_before_high {b q : ℕ} {pre post stack : List ℕ}
    (hlo : ∀ x ∈ pre, x < b) (hnd : pre.Nodup) (hq : b < q)
    (ha : zhaoTableFourContains231 (zhaoTableFourStackSort (pre ++ q :: post) (stack ++ [b])) = false)
    (hv : validMonotoneStack (stack ++ [b])) :
    (pre = [] ∨ ∃ z, pre = [z]) ∧
      zhaoTableFourStackSort (pre ++ q :: post) (stack ++ [b]) =
        zhaoTableFourStackSort post ((q :: pre.reverse ++ stack) ++ [b]) ∧
      validMonotoneStack ((q :: pre.reverse ++ stack) ++ [b]) := by
  obtain ⟨hout,hvalid⟩ := monotone_no_pop_through_high b q pre post stack hq ha hv
  refine ⟨?_,hout,hvalid⟩
  have hlos : ∀ x ∈ pre.reverse, x < b := fun x hx => hlo x (List.mem_reverse.mp hx)
  rcases at_most_one_low_below_high b q pre.reverse stack hlos (List.nodup_reverse.mpr hnd) hq hvalid with h | ⟨z,h⟩
  · exact Or.inl (by simpa using congrArg List.reverse h)
  · exact Or.inr ⟨z,by simpa using congrArg List.reverse h⟩

theorem monotone_one_high_prefix (b p : ℕ) (u t : List ℕ)
    (hb : b < p) (hlo : ∀ x ∈ u, x < b) (hu : u.Nodup)
    (ha : zhaoTableFourContains231 (zhaoTableFourStackSort (u ++ p :: t) [b]) = false) :
    (u = [] ∨ ∃ z, u = [z]) ∧
      zhaoTableFourStackSort (u ++ p :: t) [b] =
        zhaoTableFourStackSort t (p :: (u.reverse ++ [b])) ∧
      validMonotoneStack (p :: (u.reverse ++ [b])) := by
  simpa only [List.nil_append,List.append_nil,List.cons_append] using
    at_most_one_before_high (stack := []) hlo hu hb ha trivial

theorem monotone_two_high_prefix (b p q : ℕ) (u v t : List ℕ)
    (hb : b < p) (hp : p < q)
    (hloU : ∀ x ∈ u, x < b) (hloV : ∀ x ∈ v, x < b)
    (hu : u.Nodup) (hv : v.Nodup)
    (ha : zhaoTableFourContains231
      (zhaoTableFourStackSort (u ++ p :: (v ++ q :: t)) [b]) = false) :
    (u = [] ∨ ∃ z, u = [z]) ∧ (∃ z, v = [z]) ∧
      zhaoTableFourStackSort (u ++ p :: (v ++ q :: t)) [b] =
        zhaoTableFourStackSort t (q :: (v.reverse ++ p :: (u.reverse ++ [b]))) := by
  obtain ⟨hU,hout,hvalid⟩ := monotone_one_high_prefix b p u (v ++ q :: t) hb hloU hu ha
  have hqb : b < q := lt_trans hb hp
  have hstack : p :: (u.reverse ++ [b]) = ((p :: u.reverse) ++ [b]) := rfl
  rw [hout,hstack] at ha
  obtain ⟨hV,he,hvs⟩ := at_most_one_before_high (stack := p :: u.reverse) hloV hv hqb ha hvalid
  refine ⟨hU,?_,?_⟩
  · rcases hV with rfl | ⟨z, hz⟩
    · exact False.elim (hvs.1 b (by simp) (Or.inr ⟨hb,hp⟩))
    · exact ⟨z,hz⟩
  · refine hout.trans (he.trans ?_)
    congr 1
    simp only [List.cons_append,List.append_assoc]

private theorem larger_low_forces231 (b q l : ℕ) (input mids below : List ℕ)
    (hbq : b < q)
    (ha : zhaoTableFourContains231
      (zhaoTableFourStackSort input (q :: (mids ++ (l :: (below ++ [b]))))) = false) :
    ∀ x ∈ input, x < b → x ≤ l := by
  intro x hx hxb
  by_contra! hxl
  have hstack : q :: (mids ++ (l :: (below ++ [b]))) = (q :: (mids ++ l :: below)) ++ [b] := by
    simp [List.append_assoc]
  have ha' : zhaoTableFourContains231
      (zhaoTableFourStackSort input (([] ++ q :: (mids ++ l :: below)) ++ [b])) = false := by
    simpa only [List.nil_append,hstack] using ha
  obtain ⟨out, hout, hperm⟩ := monotone_high_tail_persists b q input [] (mids ++ l :: below) hbq ha'
  simp only [List.append_nil,List.nil_append, ← hstack] at hout hperm
  have hx' := hperm.mem_iff.mp hx
  have hs : [x,q,l].Sublist (out ++ q :: ((mids ++ l :: below) ++ [b])) := by
    apply (List.singleton_sublist.mpr hx').append
    apply List.Sublist.cons_cons
    exact List.singleton_sublist.mpr (by simp)
  have htrue := (monotone_contains231_iff_sublist _).mpr ⟨x,q,l,hs,hxl,lt_trans hxb hbq⟩
  rw [hout,htrue] at ha
  contradiction


theorem monotone_two_high_largest_low_prefix (b p q : ℕ) (u v t : List ℕ)
    (hb : b < p) (hp : p < q)
    (hloU : ∀ x ∈ u, x < b) (hloV : ∀ x ∈ v, x < b)
    (hu : u.Nodup) (hv : v.Nodup)
    (ha : zhaoTableFourContains231
      (zhaoTableFourStackSort (u ++ p :: (v ++ q :: t)) [b]) = false) :
    (∃ l, u = [] ∧ v = [l] ∧ l < b ∧ (∀ x ∈ t, x < b → x ≤ l)) ∨
    (∃ l r, u = [l] ∧ v = [r] ∧ r ≤ l ∧ l < b ∧ (∀ x ∈ t, x < b → x ≤ l)) := by
  obtain ⟨hU,⟨r, rfl⟩,hout⟩ := monotone_two_high_prefix b p q u v t hb hp hloU hloV hu hv ha
  have hqb := lt_trans hb hp
  have hrb := hloV r (by simp)
  rw [hout] at ha
  rcases hU with rfl | ⟨l, rfl⟩
  · left
    refine ⟨r,rfl,rfl,hrb,?_⟩
    exact larger_low_forces231 b q r t [] [p] hqb ha
  · right
    have hlb := hloU l (by simp)
    refine ⟨l,r,rfl,rfl,?_,hlb,?_⟩
    · by_contra! hlr
      have hstack : [r,p,l].Sublist ([q,r,p,l,b] : List ℕ) :=
        (List.sublist_append_left [r,p,l] [b]).cons q
      have hs := hstack.trans (monotone_stack_sublist_of_output t [q,r,p,l,b])
      have htrue := (monotone_contains231_iff_sublist _).mpr ⟨r,p,l,hs,hlr,lt_trans hrb hb⟩
      change zhaoTableFourContains231 (zhaoTableFourStackSort t [q,r,p,l,b]) = false at ha
      rw [ha] at htrue
      contradiction
    · exact larger_low_forces231 b q l t [r,p] [] hqb ha

theorem monotone_one_high_largest_low_prefix (b p : ℕ) (u t : List ℕ)
    (hb : b < p) (hlo : ∀ x ∈ u, x < b) (hu : u.Nodup)
    (ha : zhaoTableFourContains231 (zhaoTableFourStackSort (u ++ p :: t) [b]) = false) :
    u = [] ∨ ∃ l, u = [l] ∧ l < b ∧ (∀ x ∈ t, x < b → x ≤ l) := by
  obtain ⟨he,hout,_⟩ := monotone_one_high_prefix b p u t hb hlo hu ha
  rcases he with rfl | ⟨l,rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨l,rfl,hlo l (by simp),?_⟩
    rw [hout] at ha
    exact larger_low_forces231 b p l t [] [] hb ha

/- Uniform tail comparisons give reversible deletion of the forced letters. -/

private theorem uniform_tail_split {x y z : ℕ} {left right : List ℕ}
    (h : [x,y,z].Sublist (left ++ right)) :
    [x,y,z].Sublist left ∨
      ([x,y].Sublist left ∧ z ∈ right) ∨
      (x ∈ left ∧ [y,z].Sublist right) ∨
      [x,y,z].Sublist right := by
  obtain ⟨u,v,he,hu,hv⟩ := List.sublist_append_iff.mp h
  cases u with
  | nil =>
    simp only [List.nil_append] at he
    exact Or.inr (Or.inr (Or.inr (he ▸ hv)))
  | cons a u =>
    cases u with
    | nil =>
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact Or.inr (Or.inr (Or.inl ⟨List.singleton_sublist.mp hu,hv⟩))
    | cons c u =>
      cases u with
      | nil =>
        simp only [List.cons_append,List.nil_append,List.cons.injEq] at he
        obtain ⟨rfl,rfl,rfl⟩ := he
        exact Or.inr (Or.inl ⟨hu,List.singleton_sublist.mp hv⟩)
      | cons d u =>
        simp only [List.cons_append,List.cons.injEq] at he
        obtain ⟨rfl,rfl,rfl,ht⟩ := he
        have hvn : v = [] := List.eq_nil_of_length_eq_zero (by
          have hlen := congrArg List.length ht
          simp at hlen
          omega)
        simp only [hvn,List.append_nil] at ht
        subst u
        exact Or.inl hu

def UniformTail (b : ℕ) (active tail : List ℕ) : Prop :=
  ∀ a ∈ active, ∀ z ∈ tail, (z < a ↔ b < a) ∧ (a < z ↔ a < b)

theorem monotone_uniform_tail_avoidance (b : ℕ) (active tail : List ℕ)
    (hbt : b ∈ tail) (huniform : UniformTail b active tail)
    (htail : zhaoTableFourContains231 tail = false) :
    zhaoTableFourContains231 (active ++ tail) = false ↔
      zhaoTableFourContains231 (active ++ [b]) = false := by
  constructor
  · intro ha
    cases h : zhaoTableFourContains231 (active ++ [b]) with
    | false => rfl
    | true =>
      obtain ⟨x,y,z,hs,hzx,hxy⟩ := (monotone_contains231_iff_sublist _).mp h
      have hsub := hs.trans ((List.Sublist.refl active).append (List.singleton_sublist.mpr hbt))
      have hc := (monotone_contains231_iff_sublist _).mpr ⟨x,y,z,hsub,hzx,hxy⟩
      rw [ha] at hc
      contradiction
  · intro ha
    cases h : zhaoTableFourContains231 (active ++ tail) with
    | false => rfl
    | true =>
      obtain ⟨x,y,z,hs,hzx,hxy⟩ := (monotone_contains231_iff_sublist _).mp h
      rcases uniform_tail_split hs with hl | ⟨hl,hz⟩ | ⟨hx,hr⟩ | hr
      · have hc := (monotone_contains231_iff_sublist (active ++ [b])).mpr
          ⟨x,y,z, List.sublist_append_of_sublist_left hl,hzx,hxy⟩
        rw [ha] at hc
        contradiction
      · have hx : x ∈ active := hl.subset (by simp)
        have hbx := (huniform x hx z hz).1.mp hzx
        have hc := (monotone_contains231_iff_sublist (active ++ [b])).mpr
          ⟨x,y,b,hl.append (.refl [b]),hbx,hxy⟩
        rw [ha] at hc
        contradiction
      · have hy : y ∈ tail := hr.subset (by simp)
        have hz : z ∈ tail := hr.subset (by simp)
        have hxb := (huniform x hx y hy).2.mp hxy
        have hbx := (huniform x hx z hz).1.mp hzx
        omega
      · have hc := (monotone_contains231_iff_sublist _).mpr ⟨x,y,z,hr,hzx,hxy⟩
        rw [htail] at hc
        contradiction

private theorem uniform_tail_guard (b x a : ℕ) (s tail : List ℕ)
    (hbt : b ∈ tail)
    (hord : ∀ z ∈ tail, (z < a ↔ b < a) ∧ (a < z ↔ a < b)) :
    (s ++ tail).any (fun t => decide ((x < a ∧ a < t) ∨ (t < a ∧ a < x))) =
      (s ++ [b]).any (fun t => decide ((x < a ∧ a < t) ∨ (t < a ∧ a < x))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_append,List.mem_singleton,decide_eq_true_eq]
  constructor
  · rintro ⟨t,ht,hh⟩
    rcases ht with ht | ht
    · exact ⟨t,Or.inl ht,hh⟩
    · refine ⟨b,Or.inr rfl,?_⟩
      obtain ⟨hl,hr⟩ := hord t ht
      exact hh.elim (fun h => Or.inl ⟨h.1,hr.mp h.2⟩) (fun h => Or.inr ⟨hl.mp h.1,h.2⟩)
  · rintro ⟨t,ht,hh⟩
    exact ⟨t,ht.elim Or.inl (fun he => Or.inr (he ▸ hbt)),hh⟩

theorem monotone_uniform_tail_push (b x : ℕ) (active tail : List ℕ)
    (hbt : b ∈ tail) (huniform : UniformTail b active tail)
    (hbase : zhaoTableFourPush x tail = ([], x :: tail)) :
    ∃ popped saved,
      zhaoTableFourPush x (active ++ tail) = (popped, saved ++ tail) ∧
      zhaoTableFourPush x (active ++ [b]) = (popped, saved ++ [b]) ∧
      (x :: active).Perm (popped ++ saved) := by
  induction active with
  | nil => exact ⟨[],[x],hbase,rfl,.refl _⟩
  | cons a s ih =>
    have he := uniform_tail_guard b x a s tail hbt (huniform a (by simp))
    by_cases h : (s ++ [b]).any (fun t => decide ((x < a ∧ a < t) ∨ (t < a ∧ a < x))) = true
    · obtain ⟨popped,saved,h₁,h₂,hperm⟩ := ih
        (fun y hy => huniform y (List.mem_cons_of_mem _ hy))
      refine ⟨a :: popped, saved, ?_, ?_, ?_⟩
      · rw [List.cons_append,zhaoTableFourPush,ite_eq_left (he.trans h),h₁]
      · rw [List.cons_append,zhaoTableFourPush,ite_eq_left h,h₂]
      · exact (List.Perm.swap a x s).trans (hperm.cons a)
    · have h' : (s ++ tail).any (fun t => decide ((x < a ∧ a < t) ∨ (t < a ∧ a < x))) ≠ true :=
        fun hh => h (he.symm.trans hh)
      refine ⟨[], x :: a :: s, ?_, ?_, .refl _⟩
      · rw [List.cons_append,zhaoTableFourPush,ite_eq_right h']; rfl
      · rw [List.cons_append,zhaoTableFourPush,ite_eq_right h]; rfl

theorem monotone_uniform_tail_process (b : ℕ) (input active tail : List ℕ)
    (hbt : b ∈ tail) (huniform : UniformTail b (input ++ active) tail)
    (hbase : ∀ x ∈ input, zhaoTableFourPush x tail = ([], x :: tail)) :
    ∃ out, zhaoTableFourStackSort input (active ++ tail) = out ++ tail ∧
      zhaoTableFourStackSort input (active ++ [b]) = out ++ [b] ∧
      (input ++ active).Perm out := by
  induction input generalizing active with
  | nil => exact ⟨active,rfl,rfl,.refl _⟩
  | cons x input ih =>
    obtain ⟨p,s,hp,hq,hm⟩ := monotone_uniform_tail_push b x active tail hbt
      (fun y hy => huniform y (by simp [hy])) (hbase x (by simp))
    have hms : (x :: input ++ active).Perm (p ++ (input ++ s)) := by
      have h₁ : (x :: input ++ active).Perm (input ++ x :: active) :=
        List.perm_cons_append_cons x (.refl _)
      have h₂ : (input ++ (p ++ s)).Perm (p ++ (input ++ s)) := by
        simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := input) (l₂ := p)).append_right s
      exact h₁.trans ((hm.append_left input).trans h₂)
    obtain ⟨out,h₁,h₂,hout⟩ := ih s
      (fun y hy => huniform y (hms.mem_iff.mpr (List.mem_append_right _ hy)))
      (fun y hy => hbase y (List.mem_cons_of_mem _ hy))
    refine ⟨p ++ out, ?_, ?_, hms.trans (hout.append_left p)⟩
    · rw [zhaoTableFourStackSort,hp]
      change p ++ zhaoTableFourStackSort input (s ++ tail) = _
      rw [h₁,List.append_assoc]
    · rw [zhaoTableFourStackSort,hq]
      change p ++ zhaoTableFourStackSort input (s ++ [b]) = _
      rw [h₂,List.append_assoc]


theorem monotone_single_high_reduction (b p : ℕ) (input tail : List ℕ)
    (hb : b < p) (hlo : ∀ x ∈ input, x < b)
    (htp : ∀ z ∈ tail, z < p)
    (hbt : b ∈ tail)
    (huniform : UniformTail b input (p :: tail))
    (htail : zhaoTableFourContains231 (p :: tail) = false) :
    zhaoTableFourContains231 (zhaoTableFourStackSort input (p :: tail)) = false ↔
      zhaoTableFourContains231 (zhaoTableFourStackSort input [b]) = false := by
  have hpush : ∀ x ∈ input, zhaoTableFourPush x (p :: tail) = ([], x :: p :: tail) := by
    intro x hx
    have hn : tail.any (fun t => decide ((x < p ∧ p < t) ∨ (t < p ∧ p < x))) ≠ true := by
      intro hc
      obtain ⟨z,hz,hc⟩ := List.any_eq_true.mp hc
      have hh := htp z hz
      have hxlt := hlo x hx
      have hc' : (x < p ∧ p < z) ∨ (z < p ∧ p < x) := of_decide_eq_true hc
      omega
    rw [zhaoTableFourPush, ite_eq_right hn]
  have hbu : b ∈ p :: tail := List.mem_cons_of_mem _ hbt
  obtain ⟨out,hfull,hreduce,hperm⟩ := monotone_uniform_tail_process b input [] (p :: tail)
    hbu (by simpa only [List.append_nil] using huniform) hpush
  have hu : UniformTail b out (p :: tail) := by
    intro a ha
    exact huniform a (by simpa using hperm.mem_iff.mpr ha)
  simp only [List.nil_append] at hfull hreduce
  rw [hfull,hreduce]
  exact monotone_uniform_tail_avoidance b out (p :: tail) hbu hu htail

theorem monotone_single_high_reduction_first (b p : ℕ) (input : List ℕ)
    (hb : b < p) (hlo : ∀ x ∈ input, x < b) :
    zhaoTableFourContains231 (zhaoTableFourStackSort (p :: input) [b]) = false ↔
      zhaoTableFourContains231 (zhaoTableFourStackSort input [b]) = false := by
  have hx : zhaoTableFourStackSort (p :: input) [b] = zhaoTableFourStackSort input [p,b] := by
    simp [zhaoTableFourStackSort,zhaoTableFourPush]
  rw [hx]
  apply monotone_single_high_reduction b p input [b] hb hlo
  · simpa
  · simp
  · intro a ha z hz
    have h := hlo a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> omega
  · simp [zhaoTableFourContains231,zhaoTableFourContains231After]

theorem monotone_single_high_reduction_second (b p l : ℕ) (input : List ℕ)
    (hb : b < p) (hl : l < b) (hlo : ∀ x ∈ input, x < l) :
    zhaoTableFourContains231 (zhaoTableFourStackSort (l :: p :: input) [b]) = false ↔
      zhaoTableFourContains231 (zhaoTableFourStackSort input [b]) = false := by
  have hx : zhaoTableFourStackSort (l :: p :: input) [b] =
      zhaoTableFourStackSort input [p,l,b] := by
    have hg : [b].any (fun t => decide ((p < l ∧ l < t) ∨ (t < l ∧ l < p))) ≠ true := by
      simp
      omega
    have h₁ : zhaoTableFourStackSort (l :: p :: input) [b] =
        zhaoTableFourStackSort (p :: input) [l,b] := by simp [zhaoTableFourStackSort,zhaoTableFourPush]
    rw [h₁,zhaoTableFourStackSort,zhaoTableFourPush,ite_eq_right hg]
    rfl
  rw [hx]
  apply monotone_single_high_reduction b p input [l,b] hb (fun x hx => lt_trans (hlo x hx) hl)
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> omega
  · simp
  · intro a ha z hz
    have h := hlo a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> omega
  · simp [zhaoTableFourContains231,zhaoTableFourContains231After]
    omega


private theorem anchor_popped_when_guard_true {q x : ℕ} {s : List ℕ}
    (hg : s.any (fun t => decide ((x < q ∧ q < t) ∨ (t < q ∧ q < x))) = true) :
    q ∈ (zhaoTableFourPush x (q :: s)).1 := by
  rcases he : zhaoTableFourPush x s with ⟨p,t⟩
  rw [zhaoTableFourPush, ite_eq_left hg, he]
  exact List.mem_cons_self

private theorem uniform_tail_push_with_anchor (b q x : ℕ) (active shared tail : List ℕ)
    (hbt : b ∈ tail) (huniform : UniformTail b (q :: active) tail)
    (hsafe : q ∉ (zhaoTableFourPush x (active ++ q :: (shared ++ tail))).1 ∨
      q ∉ (zhaoTableFourPush x (active ++ q :: (shared ++ [b]))).1) :
    ∃ p s, zhaoTableFourPush x (active ++ q :: (shared ++ tail)) = (p,s ++ q :: (shared ++ tail)) ∧
      zhaoTableFourPush x (active ++ q :: (shared ++ [b])) = (p,s ++ q :: (shared ++ [b])) ∧
      (x :: active).Perm (p ++ s) := by
  induction active with
  | nil =>
    have he := uniform_tail_guard b x q shared tail hbt (huniform q (by simp))
    simp only [List.nil_append] at he hsafe
    have hg : (shared ++ [b]).any (fun t => decide ((x < q ∧ q < t) ∨ (t < q ∧ q < x))) ≠ true := by
      intro h
      exact hsafe.elim
        (fun hnot => hnot (anchor_popped_when_guard_true (he.trans h)))
        (fun hnot => hnot (anchor_popped_when_guard_true h))
    have hg' := fun ht => hg (he.symm.trans ht)
    refine ⟨[],[x],?_,?_,.refl _⟩
    · rw [List.nil_append,zhaoTableFourPush,ite_eq_right hg']
      rfl
    · rw [List.nil_append,zhaoTableFourPush,ite_eq_right hg]
      rfl
  | cons a s ih =>
    have he := uniform_tail_guard b x a (s ++ q :: shared) tail hbt (huniform a (by simp))
    simp only [List.append_assoc,List.cons_append] at he
    by_cases hg : (s ++ q :: (shared ++ [b])).any (fun t => decide ((x < a ∧ a < t) ∨ (t < a ∧ a < x))) = true
    · have hg' := he.trans hg
      have hrec : q ∉ (zhaoTableFourPush x (s ++ q :: (shared ++ tail))).1 ∨
          q ∉ (zhaoTableFourPush x (s ++ q :: (shared ++ [b]))).1 := by
        rcases hsafe with hf | hf
        · left
          rcases hp : zhaoTableFourPush x (s ++ q :: (shared ++ tail)) with ⟨p,t⟩
          rw [List.cons_append,zhaoTableFourPush,ite_eq_left hg',hp] at hf
          exact fun h => hf (List.mem_cons_of_mem _ h)
        · right
          rcases hp : zhaoTableFourPush x (s ++ q :: (shared ++ [b])) with ⟨p,t⟩
          rw [List.cons_append,zhaoTableFourPush,ite_eq_left hg,hp] at hf
          exact fun h => hf (List.mem_cons_of_mem _ h)
      obtain ⟨p,saved,hp,hq,hperm⟩ := ih (fun y hy =>
        huniform y (by
          rcases List.mem_cons.mp hy with rfl | hy
          · simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))) hrec
      refine ⟨a :: p,saved,?_,?_,(List.Perm.swap a x s).trans (hperm.cons a)⟩
      · rw [List.cons_append,zhaoTableFourPush,ite_eq_left hg',hp]
      · rw [List.cons_append,zhaoTableFourPush,ite_eq_left hg,hq]
    · have hg' := fun h => hg (he.symm.trans h)
      refine ⟨[],x :: a :: s,?_,?_,.refl _⟩
      · rw [List.cons_append,zhaoTableFourPush,ite_eq_right hg']; rfl
      · rw [List.cons_append,zhaoTableFourPush,ite_eq_right hg]; rfl

private theorem anchored_process (b q : ℕ) (input active shared tail : List ℕ)
    (hb : b < q) (ht : ∃ deeper, tail = deeper ++ [b])
    (hu : UniformTail b (q :: (input ++ active)) tail)
    (hsafe : zhaoTableFourContains231 (zhaoTableFourStackSort input (active ++ q :: (shared ++ tail))) = false ∨
      zhaoTableFourContains231 (zhaoTableFourStackSort input (active ++ q :: (shared ++ [b]))) = false) :
    ∃ out, zhaoTableFourStackSort input (active ++ q :: (shared ++ tail)) = out ++ q :: (shared ++ tail) ∧
      zhaoTableFourStackSort input (active ++ q :: (shared ++ [b])) = out ++ q :: (shared ++ [b]) ∧
      (input ++ active).Perm out := by
  induction input generalizing active with
  | nil => exact ⟨active,rfl,rfl,.refl _⟩
  | cons x input ih =>
    obtain ⟨deeper,htail⟩ := ht
    have hbt : b ∈ tail := by simp [htail]
    have hp : q ∉ (zhaoTableFourPush x (active ++ q :: (shared ++ tail))).1 ∨
        q ∉ (zhaoTableFourPush x (active ++ q :: (shared ++ [b]))).1 := by
      rcases hsafe with h | h
      · left
        rw [htail] at h ⊢
        have he : active ++ q :: (shared ++ (deeper ++ [b])) = (active ++ q :: (shared ++ deeper)) ++ [b] := by
          simp [List.append_assoc]
        rw [he] at h ⊢
        intro hpop
        have hqb := monotone_popped_le_bottom_of_sortable h q hpop
        omega
      · right
        have he : active ++ q :: (shared ++ [b]) = (active ++ q :: shared) ++ [b] := by simp
        rw [he] at h ⊢
        intro hpop
        have hqb := monotone_popped_le_bottom_of_sortable h q hpop
        omega
    obtain ⟨p,s,hp',hq',hperm⟩ := uniform_tail_push_with_anchor b q x active shared tail hbt
      (fun y hy => hu y (by
        rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hy))) hp
    have hmove : (x :: input ++ active).Perm (p ++ (input ++ s)) := by
      have h₁ : (x :: input ++ active).Perm (input ++ x :: active) :=
        List.perm_cons_append_cons x (.refl _)
      have h₂ : (input ++ (p ++ s)).Perm (p ++ (input ++ s)) := by
        simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := input) (l₂ := p)).append_right s
      exact h₁.trans ((hperm.append_left input).trans h₂)
    have hsuf : zhaoTableFourContains231 (zhaoTableFourStackSort input (s ++ q :: (shared ++ tail))) = false ∨
        zhaoTableFourContains231 (zhaoTableFourStackSort input (s ++ q :: (shared ++ [b]))) = false := by
      rcases hsafe with h | h
      · left
        rw [zhaoTableFourStackSort,hp'] at h
        exact avoid_suffix h
      · right
        rw [zhaoTableFourStackSort,hq'] at h
        exact avoid_suffix h
    have hu' : UniformTail b (q :: (input ++ s)) tail := by
      intro y hy
      apply hu y
      rcases List.mem_cons.mp hy with rfl | hy
      · simp
      · exact List.mem_cons_of_mem _ (hmove.mem_iff.mpr (List.mem_append_right _ hy))
    obtain ⟨out,hf,hs,ho⟩ := ih s hu' hsuf
    refine ⟨p ++ out,?_,?_,hmove.trans (ho.append_left p)⟩
    · rw [zhaoTableFourStackSort,hp']
      change p ++ zhaoTableFourStackSort input (s ++ q :: (shared ++ tail)) = _
      rw [hf,List.append_assoc]
    · rw [zhaoTableFourStackSort,hq']
      change p ++ zhaoTableFourStackSort input (s ++ q :: (shared ++ [b])) = _
      rw [hs,List.append_assoc]

theorem monotone_anchored_reduction (b q : ℕ) (input active shared tail : List ℕ)
    (hb : b < q) (ht : ∃ deeper, tail = deeper ++ [b])
    (hu : UniformTail b (q :: (input ++ active ++ shared)) tail)
    (havoid : zhaoTableFourContains231 tail = false) :
    zhaoTableFourContains231 (zhaoTableFourStackSort input (active ++ q :: (shared ++ tail))) = false ↔
      zhaoTableFourContains231 (zhaoTableFourStackSort input (active ++ q :: (shared ++ [b]))) = false := by
  have hbt : b ∈ tail := by
    obtain ⟨deeper,rfl⟩ := ht
    simp
  have hsolve (h : zhaoTableFourContains231 (zhaoTableFourStackSort input (active ++ q :: (shared ++ tail))) = false ∨
      zhaoTableFourContains231 (zhaoTableFourStackSort input (active ++ q :: (shared ++ [b]))) = false) :
      zhaoTableFourContains231 (zhaoTableFourStackSort input (active ++ q :: (shared ++ tail))) = false ↔
        zhaoTableFourContains231 (zhaoTableFourStackSort input (active ++ q :: (shared ++ [b]))) = false := by
    have hbase : UniformTail b (q :: (input ++ active)) tail := by
      intro y hy
      apply hu y
      rcases List.mem_cons.mp hy with rfl | hy
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hy)
    obtain ⟨out,hf,hs,hp⟩ := anchored_process b q input active shared tail hb ht hbase h
    have hu' : UniformTail b ((out ++ [q]) ++ shared) tail := by
      intro y hy
      apply hu y
      rcases List.mem_append.mp hy with hy | hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hp.mem_iff.mpr hy))
        · simp only [List.mem_singleton] at hy
          simp [hy]
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hy)
    rw [hf,hs]
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
      monotone_uniform_tail_avoidance b ((out ++ [q]) ++ shared) tail hbt hu' havoid
  exact ⟨fun hf => (hsolve (Or.inl hf)).mp hf, fun hs => (hsolve (Or.inr hs)).mpr hs⟩


private theorem step_above_min {x y : ℕ} {u s : List ℕ}
    (hyx : y < x) (hy : ∀ z ∈ s, y ≤ z) :
    zhaoTableFourStackSort (x :: u) (y :: s) = zhaoTableFourStackSort u (x :: y :: s) := by
  have h : s.any (fun t => decide ((x < y ∧ y < t) ∨ (t < y ∧ y < x))) ≠ true := by
    intro h
    obtain ⟨z,hz,hc⟩ := List.any_eq_true.mp h
    have hl := hy z hz
    have hc' : (x < y ∧ y < z) ∨ (z < y ∧ y < x) := of_decide_eq_true hc
    omega
  simp only [zhaoTableFourStackSort,zhaoTableFourPush,ite_eq_right h,List.nil_append]

private theorem step_below_max {x y : ℕ} {u s : List ℕ}
    (hxy : x < y) (hy : ∀ z ∈ s, z ≤ y) :
    zhaoTableFourStackSort (x :: u) (y :: s) = zhaoTableFourStackSort u (x :: y :: s) := by
  have h : s.any (fun t => decide ((x < y ∧ y < t) ∨ (t < y ∧ y < x))) ≠ true := by
    intro h
    obtain ⟨z,hz,hc⟩ := List.any_eq_true.mp h
    have hl := hy z hz
    have hc' : (x < y ∧ y < z) ∨ (z < y ∧ y < x) := of_decide_eq_true hc
    omega
  simp only [zhaoTableFourStackSort,zhaoTableFourPush,ite_eq_right h,List.nil_append]

private theorem uniform_middle_three (b p l : ℕ) (u : List ℕ)
    (hb : b < p) (hl : l < b) (ht : ∀ z ∈ u, z < l ∨ p < z) :
    UniformTail b u [l,p,b] ∧ UniformTail b u [p,l,b] := by
  constructor <;> intro x hx z hz <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz <;>
    rcases ht x hx with h | h <;> rcases hz with rfl | rfl | rfl <;> omega

theorem monotone_two_high_reduction_first (b p q l : ℕ) (input : List ℕ)
    (hb : b < p) (hl : l < b) (hq : p < q)
    (hrest : ∀ z ∈ input, z < l ∨ p < z) :
    zhaoTableFourContains231 (zhaoTableFourStackSort (p :: l :: q :: input) [b]) = false ↔
      zhaoTableFourContains231 (zhaoTableFourStackSort (q :: input) [b]) = false := by
  have h₁ : zhaoTableFourStackSort (p :: l :: q :: input) [b] =
      zhaoTableFourStackSort (l :: q :: input) [p,b] := by
    simp [zhaoTableFourStackSort,zhaoTableFourPush]
  have h₂ : zhaoTableFourStackSort (l :: q :: input) [p,b] =
      zhaoTableFourStackSort (q :: input) [l,p,b] :=
    step_below_max (lt_trans hl hb) (by simpa using hb.le)
  have h₃ : zhaoTableFourStackSort (q :: input) [l,p,b] =
      zhaoTableFourStackSort input [q,l,p,b] := by
    apply step_above_min (lt_trans hl (lt_trans hb hq))
    intro z hz
    simp at hz
    rcases hz with rfl | rfl <;> omega
  have h₄ : zhaoTableFourStackSort (q :: input) [b] = zhaoTableFourStackSort input [q,b] := by
    simp [zhaoTableFourStackSort,zhaoTableFourPush]
  rw [h₁,h₂,h₃,h₄]
  have h := monotone_anchored_reduction b q input [] [] [l,p,b] (lt_trans hb hq) ⟨[l,p],rfl⟩
  apply h
  · apply (uniform_middle_three b p l _ hb hl _).1
    intro z hz
    simp only [List.append_nil,List.mem_cons] at hz
    exact hz.elim (fun he => Or.inr (he ▸ hq)) (hrest z)
  · simp [zhaoTableFourContains231,zhaoTableFourContains231After]
    omega


theorem monotone_two_high_reduction_second (b p q l r : ℕ) (input : List ℕ)
    (hb : b < p) (hl : l < b) (hq : p < q) (hr : r < l)
    (hrest : ∀ z ∈ input, z < l ∨ p < z) :
    zhaoTableFourContains231 (zhaoTableFourStackSort (l :: p :: r :: q :: input) [b]) = false ↔
      zhaoTableFourContains231 (zhaoTableFourStackSort (r :: q :: input) [b]) = false := by
  have h₁ : zhaoTableFourStackSort (l :: p :: r :: q :: input) [b] =
      zhaoTableFourStackSort (p :: r :: q :: input) [l,b] := by
    simp [zhaoTableFourStackSort,zhaoTableFourPush]
  have h₂ : zhaoTableFourStackSort (p :: r :: q :: input) [l,b] =
      zhaoTableFourStackSort (r :: q :: input) [p,l,b] :=
    step_above_min (lt_trans hl hb) (by simpa using hl.le)
  have h₃ : zhaoTableFourStackSort (r :: q :: input) [p,l,b] =
      zhaoTableFourStackSort (q :: input) [r,p,l,b] := by
    apply step_below_max (lt_trans hr (lt_trans hl hb))
    intro z hz
    simp at hz
    rcases hz with rfl | rfl <;> omega
  have h₄ : zhaoTableFourStackSort (q :: input) [r,p,l,b] =
      zhaoTableFourStackSort input [q,r,p,l,b] := by
    apply step_above_min (lt_trans hr (lt_trans hl (lt_trans hb hq)))
    intro z hz
    simp at hz
    rcases hz with rfl | rfl | rfl <;> omega
  have h₅ : zhaoTableFourStackSort (r :: q :: input) [b] =
      zhaoTableFourStackSort (q :: input) [r,b] := by
    simp [zhaoTableFourStackSort,zhaoTableFourPush]
  have h₆ : zhaoTableFourStackSort (q :: input) [r,b] =
      zhaoTableFourStackSort input [q,r,b] :=
    step_above_min (lt_trans hr (lt_trans hl (lt_trans hb hq))) (by simpa using (lt_trans hr hl).le)
  rw [h₁,h₂,h₃,h₄,h₅,h₆]
  have h := monotone_anchored_reduction b q input [] [r] [p,l,b]
    (lt_trans hb hq) ⟨[p,l],rfl⟩
  apply h
  · apply (uniform_middle_three b p l _ hb hl _).2
    intro z hz
    simp only [List.append_nil,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hz
    rcases hz with he | hz | he
    · exact Or.inr (he ▸ hq)
    · exact hrest z hz
    · exact Or.inl (he ▸ hr)
  · simp [zhaoTableFourContains231,zhaoTableFourContains231After]
    omega

/- The list bijections give cardinalities for each support and first letter. -/

noncomputable def monotoneWords (s : Finset ℕ) : Finset (List ℕ) :=
  s.toList.permutations.toFinset

def monotoneSortable (b : ℕ) (u : List ℕ) : Prop :=
  zhaoTableFourContains231 (zhaoTableFourStackSort u [b]) = false

instance (b : ℕ) (u : List ℕ) : Decidable (monotoneSortable b u) :=
  inferInstanceAs (Decidable (_ = (false : Bool)))

noncomputable def monotoneSortableWords (b : ℕ) (s : Finset ℕ) : Finset (List ℕ) :=
  (monotoneWords s).filter (monotoneSortable b)

noncomputable def monotoneFiber (b : ℕ) (s : Finset ℕ) : ℕ :=
  (monotoneSortableWords b s).card

theorem monotone_mem_words (u : List ℕ) (s : Finset ℕ) :
    u ∈ monotoneWords s ↔ u.Nodup ∧ u.toFinset = s := by
  rw [monotoneWords,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro hp
    exact ⟨hp.nodup_iff.mpr (Finset.nodup_toList _), by ext x; simp [hp.mem_iff]⟩
  · rintro ⟨hn,rfl⟩
    exact (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr (by simp)

theorem monotone_mem_sortable_words (b : ℕ) (s : Finset ℕ) (u : List ℕ) :
    u ∈ monotoneSortableWords b s ↔
      u.Nodup ∧ u.toFinset = s ∧ monotoneSortable b u := by
  simp [monotoneSortableWords,monotone_mem_words,and_assoc]

private theorem monotone_nodup_bottom {b : ℕ} {s : Finset ℕ} {u : List ℕ}
    (hb : b ∉ s) (hn : u.Nodup) (ht : u.toFinset = s) : (u ++ [b]).Nodup := by
  have hp : (b :: u).Perm (u ++ [b]) := List.perm_cons_append_cons b (by simp)
  exact hp.nodup_iff.mp (List.nodup_cons.mpr ⟨fun h => hb (ht ▸ List.mem_toFinset.mpr h), hn⟩)

theorem monotone_sortable_words_empty (b : ℕ) : monotoneSortableWords b ∅ = {[]} := by
  ext u
  cases u with
  | nil => simp [monotone_mem_sortable_words,monotoneSortable,zhaoTableFourStackSort,
      zhaoTableFourContains231,zhaoTableFourContains231After]
  | cons x u => simp [monotone_mem_sortable_words]

def monotoneHighSet (b : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter (b < ·)

def monotoneLowSet (b : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter (· < b)

theorem monotone_card_high_add_low (b : ℕ) (s : Finset ℕ) (hb : b ∉ s) :
    (monotoneHighSet b s).card + (monotoneLowSet b s).card = s.card := by
  have he : monotoneLowSet b s = s.filter (fun x => ¬ b < x) := by
    ext x
    simp only [monotoneLowSet,Finset.mem_filter]
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,by omega⟩
    · rintro ⟨hx,h⟩
      have hne : x ≠ b := by rintro rfl; exact hb hx
      exact ⟨hx,by omega⟩
  rw [he,monotoneHighSet]
  exact Finset.card_filter_add_card_filter_not _

private theorem descend_finset_unique (v w : List ℕ)
    (hv : v.Pairwise (· > ·)) (hw : w.Pairwise (· > ·)) (he : v.toFinset = w.toFinset) :
    v = w := by
  have hnV := hv.imp (fun {a b : ℕ} h => (ne_of_gt h : a ≠ b))
  have hnW := hw.imp (fun {a b : ℕ} h => (ne_of_gt h : a ≠ b))
  have hp : v.Perm w := (List.perm_ext_iff_of_nodup hnV hnW).mpr (by
    intro x
    simpa only [List.mem_toFinset] using (show x ∈ v.toFinset ↔ x ∈ w.toFinset by rw [he]))
  exact hp.eq_of_pairwise' hv hw

private theorem monotone_output_avoids_when_empty (b : ℕ) :
    monotoneSortable b [] := by
  simp [monotoneSortable,zhaoTableFourStackSort,zhaoTableFourContains231,zhaoTableFourContains231After]

private theorem monotone_decreasing_completion (u v d : List ℕ)
    (hd : d.Pairwise (· > ·)) (hv : v.Pairwise (· > ·))
    (he : u.toFinset ∪ v.toFinset = d.toFinset)
    (hsep : ∀ x ∈ u, ∀ y ∈ v, y < x) (hn : u.Nodup) :
    (d.take u.length).toFinset = u.toFinset ∧ d.drop u.length = v := by
  let sorted := (u.toFinset.sort (· ≥ ·))
  have hs : sorted.Pairwise (· > ·) :=
    (Finset.sortedGT_sort _).pairwise
  have hset : sorted.toFinset = u.toFinset := Finset.sort_toFinset _ _
  have hsort : (sorted ++ v).Pairwise (· > ·) := by
    apply List.pairwise_append.mpr
    refine ⟨hs,hv,?_⟩
    intro x hx y hy
    apply hsep x _ y hy
    apply List.mem_toFinset.mp
    rw [← hset]
    exact List.mem_toFinset.mpr hx
  have heq : d = sorted ++ v := by
    apply descend_finset_unique d _ hd hsort
    rw [List.toFinset_append,hset,he]
  have hlen : sorted.length = u.length := by
    simp [sorted, List.toFinset_card_of_nodup hn]
  rw [heq,List.take_left' hlen,List.drop_left' hlen,hset]
  exact ⟨rfl,rfl⟩

private theorem monotone_cut_word_mem (b m : ℕ) (d u : List ℕ) (r : ℕ)
    (hd : d.Pairwise (· > ·))
    (hinterval : ∀ x ∈ d, m < x ∧ x < b) (hmb : m < b)
    (hu : u ∈ monotoneSortableWords b (d.take r).toFinset) :
    u ++ m :: d.drop r ∈ monotoneSortableWords b (insert m d.toFinset) := by
  obtain ⟨hnu,huSet,huSort⟩ := (monotone_mem_sortable_words b _ _).mp hu
  have hmem : ∀ x ∈ u, x ∈ d.take r := fun x hx =>
    List.mem_toFinset.mp (huSet ▸ List.mem_toFinset.mpr hx)
  have hdisj : ∀ x ∈ u, ∀ y ∈ d.drop r, y < x := by
    intro x hx y hy
    have hp' : (d.take r ++ d.drop r).Pairwise (· > ·) := by simpa using hd
    exact (List.pairwise_append.mp hp').2.2 x (hmem x hx) y hy
  have hleft : ∀ x ∈ u, m < x ∧ x < b := fun x hx => hinterval x (List.mem_of_mem_take (hmem x hx))
  have hright : ∀ x ∈ d.drop r, m < x ∧ x < b := fun x hx => hinterval x (List.mem_of_mem_drop hx)
  have hdesc : (d.drop r).Pairwise (· > ·) := hd.sublist (List.drop_sublist _ _)
  have hnd : (u ++ m :: d.drop r).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnu,List.nodup_cons.mpr ⟨?_,hdesc.imp (fun {a c} h => (ne_of_gt h : a ≠ c))⟩,?_⟩
    · intro hm
      exact (Nat.lt_irrefl _) (hright m hm).1
    · intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ne_of_gt (hleft x hx).1
      · exact ne_of_gt (hdisj x hx y hy)
  have hbd : b ∉ (u ++ m :: d.drop r).toFinset := by
    simp only [List.mem_toFinset,List.mem_append,List.mem_cons]
    rintro (hm | hm | hm)
    · exact (Nat.lt_irrefl _) (hleft b hm).2
    · omega
    · exact (Nat.lt_irrefl _) (hright b hm).2
  have hwhole := monotone_nodup_bottom hbd hnd rfl
  have hset : (u ++ m :: d.drop r).toFinset = insert m d.toFinset := by
    rw [List.toFinset_append,huSet,List.toFinset_cons, Finset.union_insert]
    congr 1
    rw [← List.toFinset_append,List.take_append_drop]
  refine (monotone_mem_sortable_words b _ _).mpr ⟨hnd,hset,?_⟩
  exact (monotone_low_sortable_iff_split m b u (d.drop r) hwhole hleft hright hmb).mpr
    ⟨huSort,hdesc,hdisj⟩

theorem monotone_low_fiber_cut (b m : ℕ) (d : List ℕ)
    (hd : d.Pairwise (· > ·))
    (hinterval : ∀ x ∈ d, m < x ∧ x < b) (hmb : m < b) :
    monotoneFiber b (insert m d.toFinset) =
      ∑ r ∈ Finset.range (d.length + 1), monotoneFiber b (d.take r).toFinset := by
  let cuts := (Finset.range (d.length + 1)).sigma
    (fun r => monotoneSortableWords b (d.take r).toFinset)
  have hcard : cuts.card = (monotoneSortableWords b (insert m d.toFinset)).card := by
    refine Finset.card_bij (s := cuts) (fun a _ => a.2 ++ m :: d.drop a.1) ?_ ?_ ?_
    · intro a ha
      obtain ⟨_,hu⟩ := Finset.mem_sigma.mp ha
      exact monotone_cut_word_mem b m d a.2 a.1 hd hinterval hmb hu
    · rintro ⟨r,u⟩ hu ⟨s,v⟩ hv he
      obtain ⟨hr,hu⟩ := Finset.mem_sigma.mp hu
      obtain ⟨hs,hv⟩ := Finset.mem_sigma.mp hv
      obtain ⟨hnu,huSet,_⟩ := (monotone_mem_sortable_words b _ _).mp hu
      obtain ⟨hnv,hvSet,_⟩ := (monotone_mem_sortable_words b _ _).mp hv
      have hum : m ∉ u := by
        intro hm
        have hmt : m ∈ d.take r := List.mem_toFinset.mp (huSet ▸ List.mem_toFinset.mpr hm)
        exact (Nat.lt_irrefl _) (hinterval m (List.mem_of_mem_take hmt)).1
      have hvm : m ∉ v := by
        intro hm
        have hmt : m ∈ d.take s := List.mem_toFinset.mp (hvSet ▸ List.mem_toFinset.mpr hm)
        exact (Nat.lt_irrefl _) (hinterval m (List.mem_of_mem_take hmt)).1
      have huv : u = v := by
        have aux (w z : List ℕ) (hm : m ∉ w) :
            (w ++ m :: z).takeWhile (· != m) = w := by
          induction w with
          | nil => simp
          | cons x w ih =>
            obtain ⟨hx,hw⟩ := (show m ≠ x ∧ m ∉ w by simpa using hm)
            simp [hx.symm,ih hw]
        simpa only [aux _ _ hum,aux _ _ hvm] using congrArg (List.takeWhile (· != m)) he
      have hlU : u.length = r := by
        rw [← List.toFinset_card_of_nodup hnu,huSet,List.toFinset_card_of_nodup]
        · rw [List.length_take]
          exact min_eq_left (by simpa using hr : r ≤ d.length)
        · exact (hd.sublist (List.take_sublist _ _)).imp (fun {a c} h => (ne_of_gt h : a ≠ c))
      have hlV : v.length = s := by
        rw [← List.toFinset_card_of_nodup hnv,hvSet,List.toFinset_card_of_nodup]
        · rw [List.length_take]
          exact min_eq_left (by simpa using hs : s ≤ d.length)
        · exact (hd.sublist (List.take_sublist _ _)).imp (fun {a c} h => (ne_of_gt h : a ≠ c))
      have hrs : r = s := hlU.symm.trans ((congrArg List.length huv).trans hlV)
      exact congrArg₂ (fun i x => (⟨i,x⟩ : Sigma (fun _ : ℕ => List ℕ))) hrs huv
    · intro w hw
      obtain ⟨hn,he,ha⟩ := (monotone_mem_sortable_words b _ _).mp hw
      have hm : m ∈ w := List.mem_toFinset.mp (he ▸ Finset.mem_insert_self _ _)
      obtain ⟨u,v,rfl⟩ := List.append_of_mem hm
      have hnd := List.nodup_append.mp hn
      have hdisj := hnd.2.2
      have hux : ∀ x ∈ u, x ∈ d := by
        intro x hx
        have hx' : x ∈ insert m d.toFinset := he ▸ List.mem_toFinset.mpr (List.mem_append_left _ hx)
        have hxm : x ≠ m := hdisj x hx m (by simp)
        exact List.mem_toFinset.mp ((Finset.mem_insert.mp hx').resolve_left hxm)
      have hvx : ∀ x ∈ v, x ∈ d := by
        intro x hx
        have hx' : x ∈ insert m d.toFinset := he ▸ List.mem_toFinset.mpr
          (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        have hxm : x ≠ m := by
          rintro rfl
          exact (List.nodup_cons.mp hnd.2.1).1 hx
        exact List.mem_toFinset.mp ((Finset.mem_insert.mp hx').resolve_left hxm)
      have hunion : u.toFinset ∪ v.toFinset = d.toFinset := by
        ext x
        simp only [Finset.mem_union,List.mem_toFinset]
        constructor
        · exact fun hx => hx.elim (hux x) (hvx x)
        · intro hx
          have hxm : x ≠ m := by
            intro h
            exact (Nat.lt_irrefl _) (h ▸ (hinterval x hx).1)
          have hmem : x ∈ u ++ m :: v := List.mem_toFinset.mp
            (he.symm ▸ Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx))
          simp only [List.mem_append,List.mem_cons] at hmem
          exact hmem.elim Or.inl (fun hy => Or.inr (hy.resolve_left hxm))
      have hnb : b ∉ (u ++ m :: v).toFinset := by
        rw [he]
        simp only [Finset.mem_insert,List.mem_toFinset]
        intro h
        exact h.elim (by omega) (fun h => (Nat.lt_irrefl _) (hinterval b h).2)
      have hwhole := monotone_nodup_bottom hnb hn rfl
      have ⟨hu,hv,hsep⟩ := (monotone_low_sortable_iff_split m b u v hwhole
        (fun x hx => hinterval x (hux x hx)) (fun x hx => hinterval x (hvx x hx)) hmb).mp ha
      obtain ⟨htake,hdrop⟩ := monotone_decreasing_completion u v d hd hv hunion hsep hnd.1
      have hlenU : u.length ≤ d.length := by
        rw [← List.toFinset_card_of_nodup hnd.1]
        exact (Finset.card_le_card (show u.toFinset ⊆ d.toFinset from
          fun x hx => List.mem_toFinset.mpr (hux x (List.mem_toFinset.mp hx)))).trans (List.toFinset_card_le d)
      refine ⟨⟨u.length,u⟩, Finset.mem_sigma.mpr ⟨by simpa,?_⟩,?_⟩
      · exact (monotone_mem_sortable_words b _ _).mpr ⟨hnd.1,htake.symm,hu⟩
      · rw [hdrop]
  unfold monotoneFiber
  rw [← hcard,Finset.card_sigma]


def monotoneLowCount (n : ℕ) : ℕ := 2 ^ (n - 1)

theorem monotoneLowCount_sum (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), monotoneLowCount j) = 2 ^ n := by
  induction n with
  | zero => simp [monotoneLowCount]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [monotoneLowCount,Nat.add_sub_cancel,pow_succ]
    omega

theorem monotone_all_low_fiber (b : ℕ) (s : Finset ℕ) (hs : ∀ x ∈ s, x < b) :
    monotoneFiber b s = monotoneLowCount s.card := by
  induction hcard_s : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hempty : s = ∅
    · subst s
      simp [monotoneFiber,monotone_sortable_words_empty,monotoneLowCount, ← hcard_s]
    have hnon : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    let m := s.min' hnon
    have hms : m ∈ s := Finset.min'_mem _ _
    let d := (s.erase m).sort (· ≥ ·)
    have hdesc : d.Pairwise (· > ·) := (Finset.sortedGT_sort _).pairwise
    have hset : d.toFinset = s.erase m := Finset.sort_toFinset _ _
    have hwhole : insert m d.toFinset = s := by rw [hset,Finset.insert_erase hms]
    have hlen : d.length + 1 = n := by
      dsimp [d]
      rw [Finset.length_sort,Finset.card_erase_of_mem hms,hcard_s]
      have hpos := Finset.card_pos.mpr hnon
      omega
    have hcut := monotone_low_fiber_cut b m d hdesc (fun x hx => by
      have hx' : x ∈ s.erase m := hset ▸ List.mem_toFinset.mpr hx
      have hz := Finset.mem_erase.mp hx'
      exact ⟨lt_of_le_of_ne (Finset.min'_le s x hz.2) (Ne.symm hz.1),hs x hz.2⟩) (hs m hms)
    rw [hwhole] at hcut
    rw [hcut]
    have hsum : (∑ r ∈ Finset.range (d.length + 1), monotoneFiber b (d.take r).toFinset) =
        ∑ r ∈ Finset.range (d.length + 1), monotoneLowCount r := by
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r ≤ d.length := by simpa using hr
      have hnd : (d.take r).Nodup :=
        (hdesc.sublist (List.take_sublist _ _)).imp (fun {a c} h => (ne_of_gt h : a ≠ c))
      have hcard : (d.take r).toFinset.card = r := by
        rw [List.toFinset_card_of_nodup hnd,List.length_take,min_eq_left hr']
      have hrn : r < n := by omega
      simpa only [hcard] using ih r hrn (d.take r).toFinset (fun x hx =>
        hs x (Finset.mem_of_mem_erase (hset ▸
          List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))))) hcard
    rw [hsum,monotoneLowCount_sum,monotoneLowCount, ← hlen]
    simp


private theorem monotone_before_least_high (b p : ℕ) (u v : List ℕ) (s : Finset ℕ)
    (hb : b ∉ s) (hp : b < p)
    (hmin : ∀ x ∈ s, b < x → p ≤ x)
    (hv : u ++ p :: v ∈ monotoneSortableWords b s) :
    ∀ x ∈ u, x < b := by
  obtain ⟨hn,ht,ha⟩ := (monotone_mem_sortable_words b s _).mp hv
  have hnd := monotone_nodup_bottom hb hn ht
  intro x hx
  have hxs : x ∈ s := ht ▸ List.mem_toFinset.mpr (List.mem_append_left _ hx)
  have hxb : x ≠ b := by rintro rfl; exact hb hxs
  by_contra! hm
  have hbx : b < x := by omega
  have hsub : [x,p].Sublist (u ++ p :: v) :=
    (List.singleton_sublist.mpr hx).append (List.singleton_sublist.mpr (by simp))
  have hlt := monotone_high_pair_increases b _ hnd ha hbx hp hsub
  exact (Nat.not_lt_of_ge (hmin x hxs hbx)) hlt

private theorem monotone_cons_words_erase (p : ℕ) (s : Finset ℕ) (u : List ℕ)
    (hp : p ∈ s) :
    (p :: u).Nodup ∧ (p :: u).toFinset = s ↔ u ∈ monotoneWords (s.erase p) := by
  rw [monotone_mem_words,List.nodup_cons,List.toFinset_cons]
  constructor
  · rintro ⟨⟨hn,hnd⟩,he⟩
    refine ⟨hnd,?_⟩
    rw [← he,Finset.erase_insert (by simpa using hn)]
  · rintro ⟨hnd,he⟩
    have hn : p ∉ u := by
      intro hm
      have hp' : p ∈ s.erase p := he ▸ List.mem_toFinset.mpr hm
      exact (Finset.mem_erase.mp hp').1 rfl
    exact ⟨⟨hn,hnd⟩,by rw [he,Finset.insert_erase hp]⟩

private def consLetter (x : ℕ) : List ℕ ↪ List ℕ :=
  ⟨List.cons x, fun _ _ h => (List.cons.inj h).2⟩

theorem monotone_single_high_fiber (b p l : ℕ) (s : Finset ℕ)
    (hbp : b < p) (hlb : l < b) (hp : p ∈ s) (hl : l ∈ s)
    (hlo : ∀ x ∈ s, x ≠ p → x < b)
    (hmax : ∀ x ∈ s, x < b → x ≤ l) :
    monotoneFiber b s = monotoneFiber b (s.erase p) +
      monotoneFiber b ((s.erase l).erase p) := by
  let leftWords := (monotoneSortableWords b (s.erase p)).map (consLetter p)
  let rightWords := (monotoneSortableWords b ((s.erase l).erase p)).map
    ((consLetter p).trans (consLetter l))
  classical
  have hbl : b ∉ s := by
    intro h
    have := hlo b h (by omega)
    omega
  have hpl : p ∈ s.erase l := Finset.mem_erase.mpr ⟨by omega,hp⟩
  have hbranch₁ (u : List ℕ) (hu : u ∈ monotoneWords (s.erase p)) :
      monotoneSortable b (p :: u) ↔ monotoneSortable b u := by
    rcases (monotone_mem_words _ _).mp hu with ⟨_,hs⟩
    exact monotone_single_high_reduction_first b p u hbp (fun x hx => by
      have h := Finset.mem_erase.mp (hs ▸ List.mem_toFinset.mpr hx : x ∈ s.erase p)
      exact hlo x h.2 h.1)
  have hbranch₂ (u : List ℕ) (hu : u ∈ monotoneWords ((s.erase l).erase p)) :
      monotoneSortable b (l :: p :: u) ↔ monotoneSortable b u := by
    rcases (monotone_mem_words _ _).mp hu with ⟨_,hs⟩
    apply monotone_single_high_reduction_second b p l u hbp hlb
    intro x hx
    have h := Finset.mem_erase.mp (hs ▸ List.mem_toFinset.mpr hx : x ∈ (s.erase l).erase p)
    have h' := Finset.mem_erase.mp h.2
    have hm := hmax x h'.2 (hlo x h'.2 h.1)
    omega
  have heq : monotoneSortableWords b s = leftWords ∪ rightWords := by
    ext w
    constructor
    · intro hw
      have hmem := (monotone_mem_sortable_words b _ _).mp hw
      have hwp : p ∈ w := List.mem_toFinset.mp (hmem.2.1.symm ▸ hp)
      obtain ⟨u,v,rfl⟩ := List.append_of_mem hwp
      have hloU := monotone_before_least_high b p u v s hbl hbp (by
        intro x hx hb
        by_contra! hxp
        have := hlo x hx (by omega)
        omega) hw
      have hnu := hmem.1.sublist (List.sublist_append_left _ _)
      rcases monotone_one_high_largest_low_prefix b p u v hbp hloU hnu hmem.2.2 with h | ⟨a,ha,hab,hmaxV⟩
      · subst u
        have hv := (monotone_cons_words_erase p s v hp).mp ⟨hmem.1,hmem.2.1⟩
        have hs := (hbranch₁ v hv).mp hmem.2.2
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr
          ⟨v,Finset.mem_filter.mpr ⟨hv,hs⟩,rfl⟩))
      · subst u
        have hal : a ≤ l := hmax a (hmem.2.1 ▸ List.mem_toFinset.mpr (by simp)) hab
        have hla : l ≤ a := by
          have hwl : l ∈ [a] ++ p :: v := List.mem_toFinset.mp (hmem.2.1.symm ▸ hl)
          simp only [List.singleton_append,List.mem_cons] at hwl
          rcases hwl with h | h | h
          · omega
          · omega
          · exact hmaxV l h hlb
        have hla' : a = l := by omega
        subst a
        have ht := (monotone_mem_words _ _).mp ((monotone_cons_words_erase l s (p :: v) hl).mp
          ⟨hmem.1,hmem.2.1⟩)
        have hv := (monotone_cons_words_erase p (s.erase l) v hpl).mp ht
        have hs := (hbranch₂ v hv).mp hmem.2.2
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr
          ⟨v,Finset.mem_filter.mpr ⟨hv,hs⟩,rfl⟩))
    · intro hw
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
        obtain ⟨hw,hs⟩ := Finset.mem_filter.mp hu
        obtain ⟨hn,he⟩ := (monotone_cons_words_erase p s u hp).mpr hw
        exact (monotone_mem_sortable_words b _ _).mpr ⟨hn,he,(hbranch₁ u hw).mpr hs⟩
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
        obtain ⟨hw,hs⟩ := Finset.mem_filter.mp hu
        have ht := (monotone_cons_words_erase p (s.erase l) u hpl).mpr hw
        obtain ⟨hn,he⟩ := (monotone_cons_words_erase l s _ hl).mpr
           ((monotone_mem_words _ _).mpr ht)
        exact (monotone_mem_sortable_words b _ _).mpr ⟨hn,he,(hbranch₂ u hw).mpr hs⟩
  have hdisj : Disjoint leftWords rightWords := by
    apply Finset.disjoint_left.mpr
    intro w hw₁ hw₂
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw₁
    obtain ⟨u,_,he⟩ := Finset.mem_map.mp hw₂
    have h : l :: p :: u = p :: v := he
    have h' := (List.cons.inj h).1
    omega
  unfold monotoneFiber
  rw [heq,Finset.card_union_of_disjoint hdisj]
  unfold leftWords rightWords
  simp only [Finset.card_map]


private theorem monotone_prefix_pair_words (p l : ℕ) (s : Finset ℕ) (u : List ℕ)
    (hp : p ∉ s) (hl : l ∉ s) (hpl : p ≠ l) :
    ((p :: l :: u).Nodup ∧ (p :: l :: u).toFinset = insert p (insert l s) ↔ u ∈ monotoneWords s) ∧
    ((l :: p :: u).Nodup ∧ (l :: p :: u).toFinset = insert p (insert l s) ↔ u ∈ monotoneWords s) := by
  have h₁ : p ∈ insert p (insert l s) := by simp
  have h₂ : l ∈ insert l s := by simp
  have h₃ : p ∉ insert l s := by simpa [hpl] using hp
  have hfirst := monotone_cons_words_erase p (insert p (insert l s)) (l :: u) h₁
  rw [Finset.erase_insert h₃,monotone_mem_words] at hfirst
  have hfirst' := monotone_cons_words_erase l (insert l s) u h₂
  rw [Finset.erase_insert hl] at hfirst'
  refine ⟨hfirst.trans hfirst',?_⟩
  have hswap : insert l (insert p s) = insert p (insert l s) := Finset.insert_comm _ _ _
  have h₁' : l ∈ insert l (insert p s) := by simp
  have h₂' : p ∈ insert p s := by simp
  have h₃' : l ∉ insert p s := by simpa [Ne.symm hpl] using hl
  have hsecond := monotone_cons_words_erase l (insert l (insert p s)) (p :: u) h₁'
  rw [Finset.erase_insert h₃',monotone_mem_words] at hsecond
  have hsecond' := monotone_cons_words_erase p (insert p s) u h₂'
  rw [Finset.erase_insert hp] at hsecond'
  exact hswap ▸ (hsecond.trans hsecond')

private def prependMonotonePair (b p l : ℕ) (u : List ℕ) : List ℕ :=
  if u.headD b < b then l :: p :: u else p :: l :: u

private theorem prepend_monotone_pair_injective (b p l : ℕ) :
    Function.Injective (prependMonotonePair b p l) := by
  intro u v h
  have hd (w : List ℕ) : (prependMonotonePair b p l w).drop 2 = w := by
    unfold prependMonotonePair
    split <;> rfl
  simpa only [hd] using congrArg (List.drop 2) h

private theorem monotone_erased_set_before_high (b q : ℕ) (s : Finset ℕ) (word : List ℕ)
    (hb : b ∉ s) (hq : b < q) (hqs : q ∈ s)
    (hmin : ∀ x ∈ s, b < x → q ≤ x)
    (hword : word ∈ monotoneSortableWords b s) :
    (∃ t, word = q :: t) ∨ (∃ r t, r < b ∧ word = r :: q :: t) := by
  have hm := (monotone_mem_sortable_words b _ _).mp hword
  have hqword : q ∈ word := List.mem_toFinset.mp (hm.2.1.symm ▸ hqs)
  obtain ⟨pre,t,rfl⟩ := List.append_of_mem hqword
  have hlo := monotone_before_least_high b q pre t s hb hq hmin hword
  have hnd := hm.1.sublist (List.sublist_append_left _ _)
  rcases (monotone_one_high_prefix b q pre t hq hlo hnd hm.2.2).1 with h | ⟨r,hr⟩
  · exact Or.inl ⟨t,by simp [h]⟩
  · exact Or.inr ⟨r,t,hlo r (by simp [hr]),by simp [hr]⟩

private theorem monotone_support_cut_excludes (b p l : ℕ) (s : Finset ℕ)
    (hb : b < p) (hl : l < b) (hsep : ∀ x ∈ s, x < l ∨ p < x) :
    b ∉ s ∧ p ∉ s ∧ l ∉ s := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;> have hh := hsep _ h <;> omega

theorem monotone_two_high_fiber (b p l q : ℕ) (s : Finset ℕ)
    (hbp : b < p) (hlb : l < b) (hpq : p < q)
    (hsep : ∀ x ∈ s, x < l ∨ p < x)
    (hqs : q ∈ s) (hmin : ∀ x ∈ s, b < x → q ≤ x) :
    monotoneFiber b (insert p (insert l s)) = monotoneFiber b s := by
  obtain ⟨hb,hp,hl⟩ := monotone_support_cut_excludes b p l s hbp hlb hsep
  have hpl : p ≠ l := by omega
  have hfullb : b ∉ insert p (insert l s) := by
    simpa [Finset.mem_insert,show b ≠ p by omega,show b ≠ l by omega] using hb
  have hstate (u : List ℕ) (hu : u ∈ monotoneWords s) :
      ∀ x ∈ u, x < l ∨ p < x := by
    intro x hx
    have ht := ((monotone_mem_words _ _).mp hu).2
    exact hsep x (ht ▸ List.mem_toFinset.mpr hx)
  have hcase₁ (t : List ℕ) (hu : q :: t ∈ monotoneWords s) :
      monotoneSortable b (p :: l :: q :: t) ↔ monotoneSortable b (q :: t) :=
    monotone_two_high_reduction_first b p q l t hbp hlb hpq
      (fun x hx => hstate _ hu x (List.mem_cons_of_mem _ hx))
  have hcase₂ (r : ℕ) (t : List ℕ) (hr : r < b) (hu : r :: q :: t ∈ monotoneWords s) :
      monotoneSortable b (l :: p :: r :: q :: t) ↔ monotoneSortable b (r :: q :: t) := by
    have hh := hstate _ hu r (by simp)
    have hrl : r < l := by omega
    exact monotone_two_high_reduction_second b p q l r t hbp hlb hpq hrl
      (fun x hx => hstate _ hu x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
  unfold monotoneFiber
  symm
  refine Finset.card_bij (fun word _ => prependMonotonePair b p l word) ?_ ?_ ?_
  · intro u hu
    have ht := Finset.mem_filter.mp hu
    rcases monotone_erased_set_before_high b q s u hb (lt_trans hbp hpq) hqs hmin hu with
      ⟨t,rfl⟩ | ⟨r,t,hr,rfl⟩
    · have hh : ¬ q < b := by omega
      have hword : prependMonotonePair b p l (q :: t) = p :: l :: q :: t := by
        simp [prependMonotonePair,hh]
      rw [hword]
      obtain ⟨hn,he⟩ := (monotone_prefix_pair_words p l s (q :: t) hp hl hpl).1.mpr ht.1
      exact (monotone_mem_sortable_words b _ _).mpr ⟨hn,he,(hcase₁ t ht.1).mpr ht.2⟩
    · have hword : prependMonotonePair b p l (r :: q :: t) = l :: p :: r :: q :: t := by
        simp [prependMonotonePair,hr]
      rw [hword]
      obtain ⟨hn,he⟩ := (monotone_prefix_pair_words p l s (r :: q :: t) hp hl hpl).2.mpr ht.1
      exact (monotone_mem_sortable_words b _ _).mpr ⟨hn,he,(hcase₂ r t hr ht.1).mpr ht.2⟩
  · intro a _ c _ hac
    exact prepend_monotone_pair_injective b p l hac
  · intro w hw
    have hmem := (monotone_mem_sortable_words b _ _).mp hw
    have hwp : p ∈ w := List.mem_toFinset.mp (hmem.2.1.symm ▸ by simp)
    obtain ⟨pre, tail, rfl⟩ := List.append_of_mem hwp
    have hpre := monotone_before_least_high b p pre tail _ hfullb hbp (by
      intro x hx hbx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact le_rfl
      · omega
      · have hh := hsep x hx
        omega) hw
    have hn := monotone_nodup_bottom hfullb hmem.1 hmem.2.1
    have hpnt : p ∉ tail := by
      have ht := hmem.1.sublist (List.sublist_append_right pre (p :: tail))
      exact (List.nodup_cons.mp ht).1
    have hqTail : q ∈ tail := by
      have hqW : q ∈ pre ++ p :: tail := List.mem_toFinset.mp
        (hmem.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqs))
      simp only [List.mem_append,List.mem_cons] at hqW
      exact hqW.elim (fun h => False.elim (by have := hpre q h; omega))
        (fun h => h.resolve_left (by omega))
    obtain ⟨mid,t,rfl⟩ := List.append_of_mem hqTail
    have hmid : ∀ x ∈ mid, x < b := by
      intro x hx
      by_contra! hnxb
      have hxt : x ∈ mid ++ q :: t := List.mem_append_left _ hx
      have hxw : x ∈ pre ++ p :: (mid ++ q :: t) :=
        List.mem_append_right _ (List.mem_cons_of_mem _ hxt)
      have hxs : x ∈ insert p (insert l s) := hmem.2.1 ▸ List.mem_toFinset.mpr hxw
      have hxb : x ≠ b := fun he => hfullb (he ▸ hxs)
      have hbx : b < x := by omega
      have hxp : x ≠ p := fun he => hpnt (he ▸ hxt)
      have hxl : x ≠ l := by omega
      have hs : x ∈ s := (Finset.mem_insert.mp ((Finset.mem_insert.mp hxs).resolve_left hxp)).resolve_left hxl
      have hqge := hmin x hs hbx
      have hsub : [x,q].Sublist (pre ++ p :: (mid ++ q :: t)) :=
        List.sublist_append_of_sublist_right
          (((List.singleton_sublist.mpr hx).append (List.singleton_sublist.mpr (by simp))).cons p)
      have hlt := monotone_high_pair_increases b _ hn hmem.2.2 hbx (lt_trans hbp hpq) hsub
      omega
    have hnu := hmem.1.sublist (List.sublist_append_left _ _)
    have hnv := hmem.1.sublist ((List.sublist_append_left mid (q :: t) |>.cons p).trans
      (List.sublist_append_right pre _))
    rcases monotone_two_high_largest_low_prefix b p q pre mid t hbp hpq hpre hmid hnu hnv hmem.2.2 with
      ⟨a,haPre,haMid,hab,hmax⟩ | ⟨a,r,haPre,haMid,hra,hab,hmax⟩
    · subst pre
      subst mid
      have hal : a = l := by
        have haw : a ∈ insert p (insert l s) := hmem.2.1 ▸ List.mem_toFinset.mpr (by simp)
        have hal' : a ≤ l := by
          simp only [Finset.mem_insert] at haw
          rcases haw with h | h | h
          · omega
          · omega
          · have := hsep a h
            omega
        have hlw : l ∈ p :: a :: q :: t := List.mem_toFinset.mp (hmem.2.1.symm ▸ by simp)
        simp only [List.mem_cons] at hlw
        rcases hlw with h | h | h | h
        · omega
        · omega
        · omega
        · have := hmax l h hlb
          omega
      subst a
      have hword := (monotone_prefix_pair_words p l s (q :: t) hp hl hpl).1.mp ⟨hmem.1,hmem.2.1⟩
      have hs := (hcase₁ t hword).mp hmem.2.2
      exact ⟨q :: t,Finset.mem_filter.mpr ⟨hword,hs⟩,by
        simp [prependMonotonePair,show ¬ q < b by omega]⟩
    · have hr := hmid r (by simp [haMid])
      subst pre
      subst mid
      have hal : a = l := by
        have haw : a ∈ insert p (insert l s) := hmem.2.1 ▸ List.mem_toFinset.mpr (by simp)
        have hal' : a ≤ l := by
          simp only [Finset.mem_insert] at haw
          rcases haw with h | h | h
          · omega
          · omega
          · have := hsep a h
            omega
        have hlw : l ∈ a :: p :: r :: q :: t := List.mem_toFinset.mp (hmem.2.1.symm ▸ by simp)
        simp only [List.mem_cons] at hlw
        rcases hlw with h | h | h | h | h
        · omega
        · omega
        · omega
        · omega
        · have := hmax l h hlb
          omega
      subst a
      have hword := (monotone_prefix_pair_words p l s (r :: q :: t) hp hl hpl).2.mp ⟨hmem.1,hmem.2.1⟩
      have hs := (hcase₂ r t hr hword).mp hmem.2.2
      exact ⟨r :: q :: t,Finset.mem_filter.mpr ⟨hword,hs⟩,by simp [prependMonotonePair,hr]⟩


private theorem monotone_singleton_fiber (b p : ℕ) (hp : b < p) :
    monotoneFiber b {p} = 1 := by
  have h : monotoneSortableWords b {p} = {[p]} := by
    ext u
    constructor
    · intro hu
      obtain ⟨hn,he,_⟩ := (monotone_mem_sortable_words b _ _).mp hu
      have hl : u.length = 1 := by
        rw [← List.toFinset_card_of_nodup hn,he]
        simp
      obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hl
      subst u
      simp at he
      simp [he]
    · intro hu
      have hu' : u = [p] := Finset.mem_singleton.mp hu
      subst u
      have hs := (monotone_single_high_reduction_first b p [] hp (by simp)).mpr
        (monotone_output_avoids_when_empty b)
      exact (monotone_mem_sortable_words b _ _).mpr ⟨by simp,by simp,hs⟩
  simp [monotoneFiber,h]

theorem monotone_all_high_fiber (b : ℕ) (s : Finset ℕ)
    (hhi : ∀ x ∈ s, b < x) (hc : 2 ≤ s.card) :
    monotoneFiber b s = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hn,he,ha⟩ := (monotone_mem_sortable_words b _ _).mp hu
  have hl : 2 ≤ u.length := by
    rw [← List.toFinset_card_of_nodup hn,he]
    exact hc
  obtain ⟨p,q,t,rfl⟩ : ∃ p q t, u = p :: q :: t := by
    cases u with
    | nil => simp at hl
    | cons p u =>
      cases u with
      | nil => simp at hl
      | cons q t => exact ⟨p,q,t,rfl⟩
  have hp := hhi p (he ▸ List.mem_toFinset.mpr (by simp))
  have hq := hhi q (he ▸ List.mem_toFinset.mpr (by simp))
  have hb : b ∉ s := fun h => (Nat.lt_irrefl _) (hhi b h)
  have hpq := monotone_high_pair_increases b _ (monotone_nodup_bottom hb hn he) ha hp hq
    (List.sublist_append_left [p,q] t)
  obtain ⟨_,⟨z,hz⟩,_⟩ := monotone_two_high_prefix b p q [] [] t hp hpq
    (by simp) (by simp) (by simp) (by simp) ha
  simp at hz

def monotoneCount : ℕ → ℕ → ℕ
  | 0, l => monotoneLowCount l
  | 1, l => monotoneLowCount l + (if l = 0 then 0 else monotoneLowCount (l - 1))
  | h + 2, l => if l = 0 then 0 else monotoneCount (h + 1) (l - 1)

private theorem monotone_parts (b : ℕ) (s : Finset ℕ) (hb : b ∉ s) :
    monotoneHighSet b s ∪ monotoneLowSet b s = s := by
  ext x
  simp only [monotoneHighSet,monotoneLowSet,Finset.mem_union,Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    have hn : x ≠ b := fun he => hb (he ▸ hx)
    rcases lt_or_gt_of_ne hn with h | h
    · exact Or.inr ⟨hx,h⟩
    · exact Or.inl ⟨hx,h⟩

private theorem monotone_erase_low (b p : ℕ) (s : Finset ℕ) (hp : b ≤ p) :
    monotoneLowSet b (s.erase p) = monotoneLowSet b s := by
  ext x
  simp only [monotoneLowSet,Finset.mem_filter,Finset.mem_erase]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · exact fun h => ⟨⟨by omega,h.1⟩,h.2⟩

private theorem monotone_erase_high (b l : ℕ) (s : Finset ℕ) (hl : l ≤ b) :
    monotoneHighSet b (s.erase l) = monotoneHighSet b s := by
  ext x
  simp only [monotoneHighSet,Finset.mem_filter,Finset.mem_erase]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · exact fun h => ⟨⟨by omega,h.1⟩,h.2⟩

private theorem monotone_erase_same_low (b l : ℕ) (s : Finset ℕ) :
    monotoneLowSet b (s.erase l) = (monotoneLowSet b s).erase l := by
  ext x
  simp only [monotoneLowSet,Finset.mem_filter,Finset.mem_erase]
  tauto

private theorem monotone_erase_same_high (b p : ℕ) (s : Finset ℕ) :
    monotoneHighSet b (s.erase p) = (monotoneHighSet b s).erase p := by
  ext x
  simp only [monotoneHighSet,Finset.mem_filter,Finset.mem_erase]
  tauto

theorem monotone_fiber_count (b : ℕ) (s : Finset ℕ) (hb : b ∉ s) :
    monotoneFiber b s =
      monotoneCount (monotoneHighSet b s).card (monotoneLowSet b s).card := by
  induction hc : (monotoneHighSet b s).card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    let H := monotoneHighSet b s
    let L := monotoneLowSet b s
    have hH : H.card = k := hc
    have hsum := monotone_card_high_add_low b s hb
    change H.card + L.card = s.card at hsum
    change monotoneFiber b s = monotoneCount k L.card
    by_cases hzero : k = 0
    · rw [hzero]
      have hemi : H = ∅ := Finset.card_eq_zero.mp (hH.trans hzero)
      have hLs : L = s := by
        have h := monotone_parts b s hb
        change H ∪ L = s at h
        simpa [hemi] using h
      have hlo : ∀ x ∈ s, x < b := by
        intro x hx
        have hx' := Finset.mem_filter.mp (show x ∈ L from hLs.symm ▸ hx)
        exact hx'.2
      simpa only [hLs,monotoneCount] using monotone_all_low_fiber b s hlo
    have hHnon : H.Nonempty := Finset.card_pos.mp (by omega)
    let p := H.min' hHnon
    have hpH : p ∈ H := Finset.min'_mem _ _
    obtain ⟨hpS,hbp⟩ := Finset.mem_filter.mp hpH
    have hpmin : ∀ x ∈ s, b < x → p ≤ x :=
      fun x hx hbx => Finset.min'_le H x (Finset.mem_filter.mpr ⟨hx,hbx⟩)
    by_cases hLzero : L.card = 0
    · have hLempty : L = ∅ := Finset.card_eq_zero.mp hLzero
      have hHs : H = s := by
        have h := monotone_parts b s hb
        change H ∪ L = s at h
        simpa [hLempty] using h
      have hhi : ∀ x ∈ s, b < x := by
        intro x hx
        exact (Finset.mem_filter.mp (show x ∈ H from hHs.symm ▸ hx)).2
      by_cases hk : k = 1
      · have hsOne : s.card = 1 := by omega
        have hs : s = {p} := Finset.card_eq_one.mp hsOne |>.elim (fun a ha => by
          have he : p = a := Finset.mem_singleton.mp (ha ▸ hpS)
          simpa [he] using ha)
        rw [hs,monotone_singleton_fiber b p hbp]
        simp [hk,hLzero,monotoneCount,monotoneLowCount]
      · have hk' : 2 ≤ k := by omega
        rw [monotone_all_high_fiber b s hhi (by omega),hLzero]
        obtain ⟨m,rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2,by omega⟩
        simp [monotoneCount]
    have hLnon : L.Nonempty := Finset.card_pos.mp (by omega)
    let l := L.max' hLnon
    have hlL : l ∈ L := Finset.max'_mem _ _
    obtain ⟨hlS,hlb⟩ := Finset.mem_filter.mp hlL
    have hlmax : ∀ x ∈ s, x < b → x ≤ l :=
      fun x hx hxb => Finset.le_max' L x (Finset.mem_filter.mpr ⟨hx,hxb⟩)
    have hpl : p ≠ l := by omega
    let residual := (s.erase l).erase p
    have hresParts : monotoneHighSet b residual = H.erase p ∧
        monotoneLowSet b residual = L.erase l := by
      dsimp [residual]
      rw [monotone_erase_same_high,monotone_erase_high b l s hlb.le,
        monotone_erase_low b p _ hbp.le,monotone_erase_same_low]
      exact ⟨rfl,rfl⟩
    have hcR : (monotoneHighSet b residual).card = k - 1 := by
      rw [hresParts.1,Finset.card_erase_of_mem hpH,hH]
    have hlR : (monotoneLowSet b residual).card = L.card - 1 := by
      rw [hresParts.2,Finset.card_erase_of_mem hlL]
    by_cases hk : k = 1
    · have hHset : H = {p} := Finset.card_eq_one.mp (hH.trans hk) |>.elim (fun a ha => by
        have he : p = a := Finset.mem_singleton.mp (ha ▸ hpH)
        simpa [he] using ha)
      have hlo : ∀ x ∈ s, x ≠ p → x < b := by
        intro x hx hxp
        have hxb : x ≠ b := fun h => hb (h ▸ hx)
        by_contra! hn
        have hbx : b < x := by omega
        have hxH : x ∈ H := Finset.mem_filter.mpr ⟨hx,hbx⟩
        exact hxp (Finset.mem_singleton.mp (hHset ▸ hxH))
      have hleft : monotoneFiber b (s.erase p) = monotoneLowCount L.card := by
        have hset : s.erase p = L := by
          ext x
          change x ∈ s.erase p ↔ x ∈ s.filter (· < b)
          simp only [Finset.mem_erase,Finset.mem_filter]
          exact ⟨fun h => ⟨h.2,hlo x h.2 h.1⟩,fun h => ⟨by omega,h.1⟩⟩
        rw [hset]
        exact monotone_all_low_fiber b _ (fun x hx => (Finset.mem_filter.mp hx).2)
      have hright := ih (k - 1) (by omega) residual
        (fun hn => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn))) hcR
      rw [hlR,hk] at hright
      rw [monotone_single_high_fiber b p l s hbp hlb hpS hlS hlo hlmax,hleft,hright,hk]
      simp [monotoneCount,hLzero]
    · have hss : s = insert p (insert l residual) := by
        dsimp [residual]
        have hp' : p ∈ s.erase l := Finset.mem_erase.mpr ⟨hpl,hpS⟩
        rw [Finset.insert_comm p l,Finset.insert_erase hp',Finset.insert_erase hlS]
      have hsep : ∀ x ∈ residual, x < l ∨ p < x := by
        intro x hx
        have h₁ := Finset.mem_erase.mp hx
        have h₂ := Finset.mem_erase.mp h₁.2
        have hxb : x ≠ b := fun he => hb (he ▸ h₂.2)
        rcases lt_or_gt_of_ne hxb with hxb | hbx
        · have hle := hlmax x h₂.2 hxb
          exact Or.inl (by omega)
        · have hle := hpmin x h₂.2 hbx
          exact Or.inr (by omega)
      have hRnon : (monotoneHighSet b residual).Nonempty := Finset.card_pos.mp (by
        rw [hcR]
        omega)
      let q := (monotoneHighSet b residual).min' hRnon
      have hqH : q ∈ monotoneHighSet b residual := Finset.min'_mem _ _
      obtain ⟨hqs,hbq⟩ := Finset.mem_filter.mp hqH
      have hpq : p < q := (hsep q hqs).resolve_left (by omega)
      have hqmin (x : ℕ) (hx : x ∈ residual) (hbx : b < x) : q ≤ x :=
        Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx,hbx⟩)
      rw [hss,monotone_two_high_fiber b p l q residual hbp hlb hpq hsep hqs hqmin]
      rw [ih (k - 1) (by omega) residual (fun hn => hb
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn))) hcR,hlR]
      obtain ⟨m,rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2,by omega⟩
      simp [monotoneCount,hLzero]

/- Sum over first letters and identify the permutations in the fixed target. -/

private def diagonalCount (n : ℕ) : ℕ :=
  ∑ h ∈ Finset.range (n + 1), monotoneCount h (n - h)

private theorem diagonalCount_two_step (n : ℕ) :
    diagonalCount (n + 2) = monotoneLowCount (n + 2) + monotoneLowCount (n + 1) + diagonalCount n := by
  have hdiag : diagonalCount n = (∑ j ∈ Finset.range n, monotoneCount (j + 1) (n - (j + 1))) +
      monotoneCount 0 n := by
    simpa [diagonalCount] using
      (Finset.sum_range_succ' (fun j => monotoneCount j (n - j)) n)
  have hlast : (∑ j ∈ Finset.range (n + 1), monotoneCount (j + 2) (n + 2 - (j + 2))) =
      ∑ j ∈ Finset.range n, monotoneCount (j + 1) (n - (j + 1)) := by
    rw [Finset.sum_range_succ]
    have hz : monotoneCount (n + 2) (n + 2 - (n + 2)) = 0 := by simp [monotoneCount]
    rw [hz,Nat.add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hne : n + 2 - (j + 2) ≠ 0 := by omega
    have hsub : n + 2 - (j + 2) - 1 = n - (j + 1) := by omega
    simp only [monotoneCount, hne, ite_false, hsub]
  have hstart : diagonalCount (n + 2) =
      ((∑ j ∈ Finset.range (n + 1), monotoneCount (j + 2) (n + 2 - (j + 2))) +
      monotoneCount 1 (n + 1)) + monotoneCount 0 (n + 2) := by
    unfold diagonalCount
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [Nat.sub_zero,show n + 2 - 1 = n + 1 by omega,Nat.add_assoc]
  rw [hstart,hlast,hdiag]
  simp [monotoneCount]
  omega

theorem monotone_diagonal_total (n : ℕ) : diagonalCount n = 2 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [diagonalCount,monotoneCount,monotoneLowCount]
  | one => decide
  | more n ih _ =>
    rw [diagonalCount_two_step,ih]
    simp only [monotoneLowCount,Nat.add_sub_cancel,show n + 2 - 1 = n + 1 by omega]
    simp only [pow_succ]
    omega

private def sortableFull (u : List ℕ) : Prop :=
  zhaoTableFourContains231 (zhaoTableFourStackSort u []) = false

private instance (u : List ℕ) : Decidable (sortableFull u) :=
  inferInstanceAs (Decidable (_ = (false : Bool)))

private noncomputable def sortableRange (n : ℕ) : Finset (List ℕ) :=
  (monotoneWords (Finset.range n)).filter sortableFull

private theorem sortableFull_cons (b : ℕ) (u : List ℕ) :
    sortableFull (b :: u) ↔ monotoneSortable b u := by
  simp [sortableFull,monotoneSortable,zhaoTableFourStackSort,zhaoTableFourPush]

private theorem full_card_by_first (n : ℕ) :
    (sortableRange (n + 1)).card =
      ∑ b ∈ Finset.range (n + 1), monotoneFiber b ((Finset.range (n + 1)).erase b) := by
  unfold monotoneFiber
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun a _ => a.1 :: a.2) ?_ ?_ ?_
  · rintro ⟨b,u⟩ hp
    obtain ⟨hb,hu⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hn,he,hs⟩ := (monotone_mem_sortable_words b _ _).mp hu
    have hnot : b ∉ u := fun h => (Finset.mem_erase.mp (he ▸ List.mem_toFinset.mpr h)).1 rfl
    refine Finset.mem_filter.mpr ⟨(monotone_mem_words _ _).mpr ⟨List.nodup_cons.mpr ⟨hnot,hn⟩,?_⟩,
      (sortableFull_cons b u).mpr hs⟩
    rw [List.toFinset_cons,he,Finset.insert_erase hb]
  · rintro ⟨b,u⟩ _ ⟨c,v⟩ _ hp
    obtain ⟨h₁,h₂⟩ := List.cons.inj hp
    exact congrArg₂ (fun x y => (⟨x,y⟩ : Sigma (fun _ : ℕ => List ℕ))) h₁ h₂
  · intro w hw
    obtain ⟨hws,hs⟩ := Finset.mem_filter.mp hw
    obtain ⟨hn,he⟩ := (monotone_mem_words _ _).mp hws
    cases w with
    | nil =>
      have h0 : 0 ∈ Finset.range (n + 1) := by simp
      rw [← he] at h0
      simp at h0
    | cons b u =>
      have hb : b ∈ Finset.range (n + 1) := he ▸ List.mem_toFinset.mpr (by simp)
      have ht := List.nodup_cons.mp hn
      refine ⟨⟨b,u⟩,Finset.mem_sigma.mpr ⟨hb,?_⟩,rfl⟩
      refine (monotone_mem_sortable_words b _ _).mpr ⟨ht.2,?_,(sortableFull_cons b u).mp hs⟩
      rw [← he,List.toFinset_cons,Finset.erase_insert (by simpa using ht.1)]

private theorem range_low (n b : ℕ) (hb : b ≤ n) :
    monotoneLowSet b ((Finset.range (n + 1)).erase b) = Finset.range b := by
  ext x
  simp only [monotoneLowSet,Finset.mem_filter,Finset.mem_erase,Finset.mem_range]
  omega

private theorem range_high (n b : ℕ) (hb : b ≤ n) :
    (monotoneHighSet b ((Finset.range (n + 1)).erase b)).card = n - b := by
  have h := monotone_card_high_add_low b ((Finset.range (n + 1)).erase b) (by simp)
  have hm : b ∈ Finset.range (n + 1) := by simp [hb]
  rw [range_low n b hb,Finset.card_range,Finset.card_erase_of_mem hm,Finset.card_range] at h
  omega

private theorem range_card_total (n : ℕ) : (sortableRange (n + 1)).card = 2 ^ n := by
  rw [full_card_by_first, ← monotone_diagonal_total]
  have he : (∑ b ∈ Finset.range (n + 1), monotoneFiber b ((Finset.range (n + 1)).erase b)) =
      ∑ b ∈ Finset.range (n + 1), monotoneCount (n - b) b := by
    apply Finset.sum_congr rfl
    intro b hb
    have hb' : b ≤ n := by simpa using hb
    rw [monotone_fiber_count b _ (by simp), range_low n b hb',Finset.card_range,range_high n b hb']
  rw [he]
  unfold diagonalCount
  refine Finset.sum_bij (fun b _ => n - b) ?_ ?_ ?_ ?_
  · intro b hb
    simp
  · intro a ha b hb he
    simp only [Finset.mem_range] at ha hb
    omega
  · intro b hb
    simp only [Finset.mem_range] at hb
    refine ⟨n - b,by simp,by omega⟩
  · intro b hb
    simp only [Finset.mem_range] at hb
    rw [show n - (n - b) = b by omega]

private def permWord (n : ℕ) (τ : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).map (fun i => (τ i).val)

private theorem perm_word_mem (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    permWord n τ ∈ monotoneWords (Finset.range n) := by
  apply (monotone_mem_words _ _).mpr
  refine ⟨(List.nodup_finRange n).map (Fin.val_injective.comp τ.injective),?_⟩
  ext x
  simp only [permWord,List.mem_toFinset,List.mem_map,Finset.mem_range]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (τ i).isLt
  · intro hx
    exact ⟨τ.symm ⟨x,hx⟩,List.mem_finRange _,by simp⟩

private theorem perm_word_get (n : ℕ) (τ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : i.val < (permWord n τ).length) :
    (permWord n τ)[i.val] = (τ i).val := by
  simp only [permWord,List.getElem_map,List.getElem_finRange]
  rfl

private theorem perm_word_injective (n : ℕ) : Function.Injective (permWord n) := by
  intro τ σ h
  ext i
  have ht : i.val < (permWord n τ).length := by simp [permWord]
  have hs : i.val < (permWord n σ).length := by simp [permWord]
  have he := List.getElem_of_eq h ht
  rw [perm_word_get n τ i ht,perm_word_get n σ i hs] at he
  exact he

private theorem perm_word_surjective_on (n : ℕ) (w : List ℕ)
    (hw : w ∈ monotoneWords (Finset.range n)) : ∃ τ, permWord n τ = w := by
  obtain ⟨hnd,he⟩ := (monotone_mem_words _ _).mp hw
  have hlen : w.length = n := by rw [← List.toFinset_card_of_nodup hnd,he,Finset.card_range]
  have bound (i : Fin n) : w.get (Fin.cast hlen.symm i) < n := by
    apply Finset.mem_range.mp
    exact he ▸ List.mem_toFinset.mpr (List.get_mem _ _)
  let fn : Fin n → Fin n := fun i => ⟨w.get (Fin.cast hlen.symm i),bound i⟩
  have hinj : Function.Injective fn := by
    intro i j heq
    apply Fin.ext
    have hl : w.get (Fin.cast hlen.symm i) = w.get (Fin.cast hlen.symm j) :=
      congrArg Fin.val heq
    exact congrArg (fun t : Fin w.length => t.val) (hnd.injective_get hl)
  let τ := Equiv.ofBijective fn ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨τ,List.ext_getElem (by simp [permWord,hlen]) ?_⟩
  intro i hi hi'
  let j : Fin n := ⟨i,by omega⟩
  change (permWord n τ)[j.val] = w[i]
  rw [perm_word_get n τ j hi]
  rfl

private theorem target_count_eq_word_count (n : ℕ) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
      let input := (List.finRange n).map (fun i => (τ i).val)
      zhaoTableFourContains231 (zhaoTableFourStackSort input []) = false)).card =
      (sortableRange n).card := by
  refine Finset.card_bij (fun τ _ => permWord n τ) ?_ ?_ ?_
  · intro τ h
    exact Finset.mem_filter.mpr ⟨perm_word_mem n τ,(Finset.mem_filter.mp h).2⟩
  · intro τ _ σ _ h
    exact perm_word_injective n h
  · intro w hw
    obtain ⟨hw,hs⟩ := Finset.mem_filter.mp hw
    obtain ⟨τ,rfl⟩ := perm_word_surjective_on n w hw
    exact ⟨τ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  rw [target_count_eq_word_count]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simpa using range_card_total m
