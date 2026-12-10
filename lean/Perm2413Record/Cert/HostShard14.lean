import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 689..741 (53 hosts). -/
private theorem h_689 : hostCertOK (hostAt 689) = true := by decide +kernel
private theorem h_690 : hostCertOK (hostAt 690) = true := by decide +kernel
private theorem h_691 : hostCertOK (hostAt 691) = true := by decide +kernel
private theorem h_692 : hostCertOK (hostAt 692) = true := by decide +kernel
private theorem h_693 : hostCertOK (hostAt 693) = true := by decide +kernel
private theorem h_694 : hostCertOK (hostAt 694) = true := by decide +kernel
private theorem h_695 : hostCertOK (hostAt 695) = true := by decide +kernel
private theorem h_696 : hostCertOK (hostAt 696) = true := by decide +kernel
private theorem h_697 : hostCertOK (hostAt 697) = true := by decide +kernel
private theorem h_698 : hostCertOK (hostAt 698) = true := by decide +kernel
private theorem h_699 : hostCertOK (hostAt 699) = true := by decide +kernel
private theorem h_700 : hostCertOK (hostAt 700) = true := by decide +kernel
private theorem h_701 : hostCertOK (hostAt 701) = true := by decide +kernel
private theorem h_702 : hostCertOK (hostAt 702) = true := by decide +kernel
private theorem h_703 : hostCertOK (hostAt 703) = true := by decide +kernel
private theorem h_704 : hostCertOK (hostAt 704) = true := by decide +kernel
private theorem h_705 : hostCertOK (hostAt 705) = true := by decide +kernel
private theorem h_706 : hostCertOK (hostAt 706) = true := by decide +kernel
private theorem h_707 : hostCertOK (hostAt 707) = true := by decide +kernel
private theorem h_708 : hostCertOK (hostAt 708) = true := by decide +kernel
private theorem h_709 : hostCertOK (hostAt 709) = true := by decide +kernel
private theorem h_710 : hostCertOK (hostAt 710) = true := by decide +kernel
private theorem h_711 : hostCertOK (hostAt 711) = true := by decide +kernel
private theorem h_712 : hostCertOK (hostAt 712) = true := by decide +kernel
private theorem h_713 : hostCertOK (hostAt 713) = true := by decide +kernel
private theorem h_714 : hostCertOK (hostAt 714) = true := by decide +kernel
private theorem h_715 : hostCertOK (hostAt 715) = true := by decide +kernel
private theorem h_716 : hostCertOK (hostAt 716) = true := by decide +kernel
private theorem h_717 : hostCertOK (hostAt 717) = true := by decide +kernel
private theorem h_718 : hostCertOK (hostAt 718) = true := by decide +kernel
private theorem h_719 : hostCertOK (hostAt 719) = true := by decide +kernel
private theorem h_720 : hostCertOK (hostAt 720) = true := by decide +kernel
private theorem h_721 : hostCertOK (hostAt 721) = true := by decide +kernel
private theorem h_722 : hostCertOK (hostAt 722) = true := by decide +kernel
private theorem h_723 : hostCertOK (hostAt 723) = true := by decide +kernel
private theorem h_724 : hostCertOK (hostAt 724) = true := by decide +kernel
private theorem h_725 : hostCertOK (hostAt 725) = true := by decide +kernel
private theorem h_726 : hostCertOK (hostAt 726) = true := by decide +kernel
private theorem h_727 : hostCertOK (hostAt 727) = true := by decide +kernel
private theorem h_728 : hostCertOK (hostAt 728) = true := by decide +kernel
private theorem h_729 : hostCertOK (hostAt 729) = true := by decide +kernel
private theorem h_730 : hostCertOK (hostAt 730) = true := by decide +kernel
private theorem h_731 : hostCertOK (hostAt 731) = true := by decide +kernel
private theorem h_732 : hostCertOK (hostAt 732) = true := by decide +kernel
private theorem h_733 : hostCertOK (hostAt 733) = true := by decide +kernel
private theorem h_734 : hostCertOK (hostAt 734) = true := by decide +kernel
private theorem h_735 : hostCertOK (hostAt 735) = true := by decide +kernel
private theorem h_736 : hostCertOK (hostAt 736) = true := by decide +kernel
private theorem h_737 : hostCertOK (hostAt 737) = true := by decide +kernel
private theorem h_738 : hostCertOK (hostAt 738) = true := by decide +kernel
private theorem h_739 : hostCertOK (hostAt 739) = true := by decide +kernel
private theorem h_740 : hostCertOK (hostAt 740) = true := by decide +kernel
private theorem h_741 : hostCertOK (hostAt 741) = true := by decide +kernel

theorem shard14_ok (i : Nat) (hlo : 689 ≤ i) (hhi : i < 742) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 689 < 53 := by omega
  have heq : i = 689 + (i - 689) := by omega
  rw [heq]
  match i - 689, hd with
  | 0, _ => exact h_689
  | 1, _ => exact h_690
  | 2, _ => exact h_691
  | 3, _ => exact h_692
  | 4, _ => exact h_693
  | 5, _ => exact h_694
  | 6, _ => exact h_695
  | 7, _ => exact h_696
  | 8, _ => exact h_697
  | 9, _ => exact h_698
  | 10, _ => exact h_699
  | 11, _ => exact h_700
  | 12, _ => exact h_701
  | 13, _ => exact h_702
  | 14, _ => exact h_703
  | 15, _ => exact h_704
  | 16, _ => exact h_705
  | 17, _ => exact h_706
  | 18, _ => exact h_707
  | 19, _ => exact h_708
  | 20, _ => exact h_709
  | 21, _ => exact h_710
  | 22, _ => exact h_711
  | 23, _ => exact h_712
  | 24, _ => exact h_713
  | 25, _ => exact h_714
  | 26, _ => exact h_715
  | 27, _ => exact h_716
  | 28, _ => exact h_717
  | 29, _ => exact h_718
  | 30, _ => exact h_719
  | 31, _ => exact h_720
  | 32, _ => exact h_721
  | 33, _ => exact h_722
  | 34, _ => exact h_723
  | 35, _ => exact h_724
  | 36, _ => exact h_725
  | 37, _ => exact h_726
  | 38, _ => exact h_727
  | 39, _ => exact h_728
  | 40, _ => exact h_729
  | 41, _ => exact h_730
  | 42, _ => exact h_731
  | 43, _ => exact h_732
  | 44, _ => exact h_733
  | 45, _ => exact h_734
  | 46, _ => exact h_735
  | 47, _ => exact h_736
  | 48, _ => exact h_737
  | 49, _ => exact h_738
  | 50, _ => exact h_739
  | 51, _ => exact h_740
  | 52, _ => exact h_741
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
