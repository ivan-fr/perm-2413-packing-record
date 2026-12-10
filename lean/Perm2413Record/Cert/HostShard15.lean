import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 742..794 (53 hosts). -/
private theorem h_742 : hostCertOK (hostAt 742) = true := by decide +kernel
private theorem h_743 : hostCertOK (hostAt 743) = true := by decide +kernel
private theorem h_744 : hostCertOK (hostAt 744) = true := by decide +kernel
private theorem h_745 : hostCertOK (hostAt 745) = true := by decide +kernel
private theorem h_746 : hostCertOK (hostAt 746) = true := by decide +kernel
private theorem h_747 : hostCertOK (hostAt 747) = true := by decide +kernel
private theorem h_748 : hostCertOK (hostAt 748) = true := by decide +kernel
private theorem h_749 : hostCertOK (hostAt 749) = true := by decide +kernel
private theorem h_750 : hostCertOK (hostAt 750) = true := by decide +kernel
private theorem h_751 : hostCertOK (hostAt 751) = true := by decide +kernel
private theorem h_752 : hostCertOK (hostAt 752) = true := by decide +kernel
private theorem h_753 : hostCertOK (hostAt 753) = true := by decide +kernel
private theorem h_754 : hostCertOK (hostAt 754) = true := by decide +kernel
private theorem h_755 : hostCertOK (hostAt 755) = true := by decide +kernel
private theorem h_756 : hostCertOK (hostAt 756) = true := by decide +kernel
private theorem h_757 : hostCertOK (hostAt 757) = true := by decide +kernel
private theorem h_758 : hostCertOK (hostAt 758) = true := by decide +kernel
private theorem h_759 : hostCertOK (hostAt 759) = true := by decide +kernel
private theorem h_760 : hostCertOK (hostAt 760) = true := by decide +kernel
private theorem h_761 : hostCertOK (hostAt 761) = true := by decide +kernel
private theorem h_762 : hostCertOK (hostAt 762) = true := by decide +kernel
private theorem h_763 : hostCertOK (hostAt 763) = true := by decide +kernel
private theorem h_764 : hostCertOK (hostAt 764) = true := by decide +kernel
private theorem h_765 : hostCertOK (hostAt 765) = true := by decide +kernel
private theorem h_766 : hostCertOK (hostAt 766) = true := by decide +kernel
private theorem h_767 : hostCertOK (hostAt 767) = true := by decide +kernel
private theorem h_768 : hostCertOK (hostAt 768) = true := by decide +kernel
private theorem h_769 : hostCertOK (hostAt 769) = true := by decide +kernel
private theorem h_770 : hostCertOK (hostAt 770) = true := by decide +kernel
private theorem h_771 : hostCertOK (hostAt 771) = true := by decide +kernel
private theorem h_772 : hostCertOK (hostAt 772) = true := by decide +kernel
private theorem h_773 : hostCertOK (hostAt 773) = true := by decide +kernel
private theorem h_774 : hostCertOK (hostAt 774) = true := by decide +kernel
private theorem h_775 : hostCertOK (hostAt 775) = true := by decide +kernel
private theorem h_776 : hostCertOK (hostAt 776) = true := by decide +kernel
private theorem h_777 : hostCertOK (hostAt 777) = true := by decide +kernel
private theorem h_778 : hostCertOK (hostAt 778) = true := by decide +kernel
private theorem h_779 : hostCertOK (hostAt 779) = true := by decide +kernel
private theorem h_780 : hostCertOK (hostAt 780) = true := by decide +kernel
private theorem h_781 : hostCertOK (hostAt 781) = true := by decide +kernel
private theorem h_782 : hostCertOK (hostAt 782) = true := by decide +kernel
private theorem h_783 : hostCertOK (hostAt 783) = true := by decide +kernel
private theorem h_784 : hostCertOK (hostAt 784) = true := by decide +kernel
private theorem h_785 : hostCertOK (hostAt 785) = true := by decide +kernel
private theorem h_786 : hostCertOK (hostAt 786) = true := by decide +kernel
private theorem h_787 : hostCertOK (hostAt 787) = true := by decide +kernel
private theorem h_788 : hostCertOK (hostAt 788) = true := by decide +kernel
private theorem h_789 : hostCertOK (hostAt 789) = true := by decide +kernel
private theorem h_790 : hostCertOK (hostAt 790) = true := by decide +kernel
private theorem h_791 : hostCertOK (hostAt 791) = true := by decide +kernel
private theorem h_792 : hostCertOK (hostAt 792) = true := by decide +kernel
private theorem h_793 : hostCertOK (hostAt 793) = true := by decide +kernel
private theorem h_794 : hostCertOK (hostAt 794) = true := by decide +kernel

theorem shard15_ok (i : Nat) (hlo : 742 ≤ i) (hhi : i < 795) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 742 < 53 := by omega
  have heq : i = 742 + (i - 742) := by omega
  rw [heq]
  match i - 742, hd with
  | 0, _ => exact h_742
  | 1, _ => exact h_743
  | 2, _ => exact h_744
  | 3, _ => exact h_745
  | 4, _ => exact h_746
  | 5, _ => exact h_747
  | 6, _ => exact h_748
  | 7, _ => exact h_749
  | 8, _ => exact h_750
  | 9, _ => exact h_751
  | 10, _ => exact h_752
  | 11, _ => exact h_753
  | 12, _ => exact h_754
  | 13, _ => exact h_755
  | 14, _ => exact h_756
  | 15, _ => exact h_757
  | 16, _ => exact h_758
  | 17, _ => exact h_759
  | 18, _ => exact h_760
  | 19, _ => exact h_761
  | 20, _ => exact h_762
  | 21, _ => exact h_763
  | 22, _ => exact h_764
  | 23, _ => exact h_765
  | 24, _ => exact h_766
  | 25, _ => exact h_767
  | 26, _ => exact h_768
  | 27, _ => exact h_769
  | 28, _ => exact h_770
  | 29, _ => exact h_771
  | 30, _ => exact h_772
  | 31, _ => exact h_773
  | 32, _ => exact h_774
  | 33, _ => exact h_775
  | 34, _ => exact h_776
  | 35, _ => exact h_777
  | 36, _ => exact h_778
  | 37, _ => exact h_779
  | 38, _ => exact h_780
  | 39, _ => exact h_781
  | 40, _ => exact h_782
  | 41, _ => exact h_783
  | 42, _ => exact h_784
  | 43, _ => exact h_785
  | 44, _ => exact h_786
  | 45, _ => exact h_787
  | 46, _ => exact h_788
  | 47, _ => exact h_789
  | 48, _ => exact h_790
  | 49, _ => exact h_791
  | 50, _ => exact h_792
  | 51, _ => exact h_793
  | 52, _ => exact h_794
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
