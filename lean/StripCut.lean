import StripWalk
namespace AckermannBVASS.Joint.PlaneRank
open Planar.Paths.Corner
open Planar.Paths.Contraction.Path
variable {V : OrdinaryVASS d} {I : List (Fin d)} {B : Nat}

theorem pieces (t : Trail V x y) (low : Along (Low I B) t)
    (f : Point V → Bool) (mark : ∀ z, f z = true ↔ Meet I (B+UnaryPrune.W V) z)
    (h : (t.sources.filter f).length ≤ k) :
    ∃ n, n ≤ 2*k+1 ∧ Chop V (B+UnaryPrune.W V) x y n := by
  induction k using Nat.strongRecOn generalizing x y with
  | ind k ih =>
    obtain ⟨z,a,b,_,eq,no,fin⟩ := first_mark (fun p => f p = true) t
    rw [Along,eq,List.append_assoc] at low
    have la : Along (Low I B) a := by
      intro u mem
      rcases List.mem_append.mp mem with m|m
      · exact low u (List.mem_append_left _ m)
      have g := List.mem_singleton.mp m
      subst u
      exact along_start (t := b) (P := Low I B) (fun v m => low v (List.mem_append_right _ m))
    obtain ⟨i,_,stay⟩ := one_strip a la (fun u m e => no u m ((mark _).mpr e))
    have left : Chop V (B+UnaryPrune.W V) x z 1 :=
      .strip i a (fun u m => Nat.le_trans (stay u m) (Nat.le_add_right ..))
    cases b with
    | nil => exact ⟨1,by omega,left⟩
    | @cons z r y e edge tail =>
      have hit : f z = true := fin.resolve_right (by simp [word])
      rw [eq,List.filter_append,sources,List.filter_cons_of_pos hit,List.length_append,List.length_cons] at h
      have after : Along (Low I B) tail :=
        fun u m => low _ (List.mem_append_right _ (List.mem_cons_of_mem _ m))
      obtain ⟨n,len,right⟩ := ih (tail.sources.filter f).length (by omega) tail after (Nat.le_refl _)
      have mid : Chop V (B+UnaryPrune.W V) z r 1 := by
        refine .strip i (.cons e edge (.nil _)) (along_cons.mpr ⟨?_,?_⟩)
        · exact Nat.le_trans (stay z (by simp)) (Nat.le_add_right ..)
        · have w := Nat.le_trans (edge.delta i).2 (Nat.add_le_add_right (stay z (by simp)) _)
          simpa [Along,sources] using w
      exact ⟨1+(1+n),by omega,.join left (.join mid right)⟩

theorem chop_up (t : Chop V B x y k) (le : B ≤ C) : Chop V C x y k := by
  induction t with
  | strip i a h => exact .strip i a (fun _ m => Nat.le_trans (h _ m) le)
  | join _ _ a b => exact .join a b
end AckermannBVASS.Joint.PlaneRank
