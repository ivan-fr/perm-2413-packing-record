import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 901..953 (53 hosts). -/
private theorem h_901 : hostCertOK (hostAt 901) = true := by decide +kernel
private theorem h_902 : hostCertOK (hostAt 902) = true := by decide +kernel
private theorem h_903 : hostCertOK (hostAt 903) = true := by decide +kernel
private theorem h_904 : hostCertOK (hostAt 904) = true := by decide +kernel
private theorem h_905 : hostCertOK (hostAt 905) = true := by decide +kernel
private theorem h_906 : hostCertOK (hostAt 906) = true := by decide +kernel
private theorem h_907 : hostCertOK (hostAt 907) = true := by decide +kernel
private theorem h_908 : hostCertOK (hostAt 908) = true := by decide +kernel
private theorem h_909 : hostCertOK (hostAt 909) = true := by decide +kernel
private theorem h_910 : hostCertOK (hostAt 910) = true := by decide +kernel
private theorem h_911 : hostCertOK (hostAt 911) = true := by decide +kernel
private theorem h_912 : hostCertOK (hostAt 912) = true := by decide +kernel
private theorem h_913 : hostCertOK (hostAt 913) = true := by decide +kernel
private theorem h_914 : hostCertOK (hostAt 914) = true := by decide +kernel
private theorem h_915 : hostCertOK (hostAt 915) = true := by decide +kernel
private theorem h_916 : hostCertOK (hostAt 916) = true := by decide +kernel
private theorem h_917 : hostCertOK (hostAt 917) = true := by decide +kernel
private theorem h_918 : hostCertOK (hostAt 918) = true := by decide +kernel
private theorem h_919 : hostCertOK (hostAt 919) = true := by decide +kernel
private theorem h_920 : hostCertOK (hostAt 920) = true := by decide +kernel
private theorem h_921 : hostCertOK (hostAt 921) = true := by decide +kernel
private theorem h_922 : hostCertOK (hostAt 922) = true := by decide +kernel
private theorem h_923 : hostCertOK (hostAt 923) = true := by decide +kernel
private theorem h_924 : hostCertOK (hostAt 924) = true := by decide +kernel
private theorem h_925 : hostCertOK (hostAt 925) = true := by decide +kernel
private theorem h_926 : hostCertOK (hostAt 926) = true := by decide +kernel
private theorem h_927 : hostCertOK (hostAt 927) = true := by decide +kernel
private theorem h_928 : hostCertOK (hostAt 928) = true := by decide +kernel
private theorem h_929 : hostCertOK (hostAt 929) = true := by decide +kernel
private theorem h_930 : hostCertOK (hostAt 930) = true := by decide +kernel
private theorem h_931 : hostCertOK (hostAt 931) = true := by decide +kernel
private theorem h_932 : hostCertOK (hostAt 932) = true := by decide +kernel
private theorem h_933 : hostCertOK (hostAt 933) = true := by decide +kernel
private theorem h_934 : hostCertOK (hostAt 934) = true := by decide +kernel
private theorem h_935 : hostCertOK (hostAt 935) = true := by decide +kernel
private theorem h_936 : hostCertOK (hostAt 936) = true := by decide +kernel
private theorem h_937 : hostCertOK (hostAt 937) = true := by decide +kernel
private theorem h_938 : hostCertOK (hostAt 938) = true := by decide +kernel
private theorem h_939 : hostCertOK (hostAt 939) = true := by decide +kernel
private theorem h_940 : hostCertOK (hostAt 940) = true := by decide +kernel
private theorem h_941 : hostCertOK (hostAt 941) = true := by decide +kernel
private theorem h_942 : hostCertOK (hostAt 942) = true := by decide +kernel
private theorem h_943 : hostCertOK (hostAt 943) = true := by decide +kernel
private theorem h_944 : hostCertOK (hostAt 944) = true := by decide +kernel
private theorem h_945 : hostCertOK (hostAt 945) = true := by decide +kernel
private theorem h_946 : hostCertOK (hostAt 946) = true := by decide +kernel
private theorem h_947 : hostCertOK (hostAt 947) = true := by decide +kernel
private theorem h_948 : hostCertOK (hostAt 948) = true := by decide +kernel
private theorem h_949 : hostCertOK (hostAt 949) = true := by decide +kernel
private theorem h_950 : hostCertOK (hostAt 950) = true := by decide +kernel
private theorem h_951 : hostCertOK (hostAt 951) = true := by decide +kernel
private theorem h_952 : hostCertOK (hostAt 952) = true := by decide +kernel
private theorem h_953 : hostCertOK (hostAt 953) = true := by decide +kernel

theorem shard18_ok (i : Nat) (hlo : 901 ≤ i) (hhi : i < 954) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 901 < 53 := by omega
  have heq : i = 901 + (i - 901) := by omega
  rw [heq]
  match i - 901, hd with
  | 0, _ => exact h_901
  | 1, _ => exact h_902
  | 2, _ => exact h_903
  | 3, _ => exact h_904
  | 4, _ => exact h_905
  | 5, _ => exact h_906
  | 6, _ => exact h_907
  | 7, _ => exact h_908
  | 8, _ => exact h_909
  | 9, _ => exact h_910
  | 10, _ => exact h_911
  | 11, _ => exact h_912
  | 12, _ => exact h_913
  | 13, _ => exact h_914
  | 14, _ => exact h_915
  | 15, _ => exact h_916
  | 16, _ => exact h_917
  | 17, _ => exact h_918
  | 18, _ => exact h_919
  | 19, _ => exact h_920
  | 20, _ => exact h_921
  | 21, _ => exact h_922
  | 22, _ => exact h_923
  | 23, _ => exact h_924
  | 24, _ => exact h_925
  | 25, _ => exact h_926
  | 26, _ => exact h_927
  | 27, _ => exact h_928
  | 28, _ => exact h_929
  | 29, _ => exact h_930
  | 30, _ => exact h_931
  | 31, _ => exact h_932
  | 32, _ => exact h_933
  | 33, _ => exact h_934
  | 34, _ => exact h_935
  | 35, _ => exact h_936
  | 36, _ => exact h_937
  | 37, _ => exact h_938
  | 38, _ => exact h_939
  | 39, _ => exact h_940
  | 40, _ => exact h_941
  | 41, _ => exact h_942
  | 42, _ => exact h_943
  | 43, _ => exact h_944
  | 44, _ => exact h_945
  | 45, _ => exact h_946
  | 46, _ => exact h_947
  | 47, _ => exact h_948
  | 48, _ => exact h_949
  | 49, _ => exact h_950
  | 50, _ => exact h_951
  | 51, _ => exact h_952
  | 52, _ => exact h_953
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
