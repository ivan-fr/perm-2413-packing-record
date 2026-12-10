import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 954..1006 (53 hosts). -/
private theorem h_954 : hostCertOK (hostAt 954) = true := by decide +kernel
private theorem h_955 : hostCertOK (hostAt 955) = true := by decide +kernel
private theorem h_956 : hostCertOK (hostAt 956) = true := by decide +kernel
private theorem h_957 : hostCertOK (hostAt 957) = true := by decide +kernel
private theorem h_958 : hostCertOK (hostAt 958) = true := by decide +kernel
private theorem h_959 : hostCertOK (hostAt 959) = true := by decide +kernel
private theorem h_960 : hostCertOK (hostAt 960) = true := by decide +kernel
private theorem h_961 : hostCertOK (hostAt 961) = true := by decide +kernel
private theorem h_962 : hostCertOK (hostAt 962) = true := by decide +kernel
private theorem h_963 : hostCertOK (hostAt 963) = true := by decide +kernel
private theorem h_964 : hostCertOK (hostAt 964) = true := by decide +kernel
private theorem h_965 : hostCertOK (hostAt 965) = true := by decide +kernel
private theorem h_966 : hostCertOK (hostAt 966) = true := by decide +kernel
private theorem h_967 : hostCertOK (hostAt 967) = true := by decide +kernel
private theorem h_968 : hostCertOK (hostAt 968) = true := by decide +kernel
private theorem h_969 : hostCertOK (hostAt 969) = true := by decide +kernel
private theorem h_970 : hostCertOK (hostAt 970) = true := by decide +kernel
private theorem h_971 : hostCertOK (hostAt 971) = true := by decide +kernel
private theorem h_972 : hostCertOK (hostAt 972) = true := by decide +kernel
private theorem h_973 : hostCertOK (hostAt 973) = true := by decide +kernel
private theorem h_974 : hostCertOK (hostAt 974) = true := by decide +kernel
private theorem h_975 : hostCertOK (hostAt 975) = true := by decide +kernel
private theorem h_976 : hostCertOK (hostAt 976) = true := by decide +kernel
private theorem h_977 : hostCertOK (hostAt 977) = true := by decide +kernel
private theorem h_978 : hostCertOK (hostAt 978) = true := by decide +kernel
private theorem h_979 : hostCertOK (hostAt 979) = true := by decide +kernel
private theorem h_980 : hostCertOK (hostAt 980) = true := by decide +kernel
private theorem h_981 : hostCertOK (hostAt 981) = true := by decide +kernel
private theorem h_982 : hostCertOK (hostAt 982) = true := by decide +kernel
private theorem h_983 : hostCertOK (hostAt 983) = true := by decide +kernel
private theorem h_984 : hostCertOK (hostAt 984) = true := by decide +kernel
private theorem h_985 : hostCertOK (hostAt 985) = true := by decide +kernel
private theorem h_986 : hostCertOK (hostAt 986) = true := by decide +kernel
private theorem h_987 : hostCertOK (hostAt 987) = true := by decide +kernel
private theorem h_988 : hostCertOK (hostAt 988) = true := by decide +kernel
private theorem h_989 : hostCertOK (hostAt 989) = true := by decide +kernel
private theorem h_990 : hostCertOK (hostAt 990) = true := by decide +kernel
private theorem h_991 : hostCertOK (hostAt 991) = true := by decide +kernel
private theorem h_992 : hostCertOK (hostAt 992) = true := by decide +kernel
private theorem h_993 : hostCertOK (hostAt 993) = true := by decide +kernel
private theorem h_994 : hostCertOK (hostAt 994) = true := by decide +kernel
private theorem h_995 : hostCertOK (hostAt 995) = true := by decide +kernel
private theorem h_996 : hostCertOK (hostAt 996) = true := by decide +kernel
private theorem h_997 : hostCertOK (hostAt 997) = true := by decide +kernel
private theorem h_998 : hostCertOK (hostAt 998) = true := by decide +kernel
private theorem h_999 : hostCertOK (hostAt 999) = true := by decide +kernel
private theorem h_1000 : hostCertOK (hostAt 1000) = true := by decide +kernel
private theorem h_1001 : hostCertOK (hostAt 1001) = true := by decide +kernel
private theorem h_1002 : hostCertOK (hostAt 1002) = true := by decide +kernel
private theorem h_1003 : hostCertOK (hostAt 1003) = true := by decide +kernel
private theorem h_1004 : hostCertOK (hostAt 1004) = true := by decide +kernel
private theorem h_1005 : hostCertOK (hostAt 1005) = true := by decide +kernel
private theorem h_1006 : hostCertOK (hostAt 1006) = true := by decide +kernel

theorem shard19_ok (i : Nat) (hlo : 954 ≤ i) (hhi : i < 1007) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 954 < 53 := by omega
  have heq : i = 954 + (i - 954) := by omega
  rw [heq]
  match i - 954, hd with
  | 0, _ => exact h_954
  | 1, _ => exact h_955
  | 2, _ => exact h_956
  | 3, _ => exact h_957
  | 4, _ => exact h_958
  | 5, _ => exact h_959
  | 6, _ => exact h_960
  | 7, _ => exact h_961
  | 8, _ => exact h_962
  | 9, _ => exact h_963
  | 10, _ => exact h_964
  | 11, _ => exact h_965
  | 12, _ => exact h_966
  | 13, _ => exact h_967
  | 14, _ => exact h_968
  | 15, _ => exact h_969
  | 16, _ => exact h_970
  | 17, _ => exact h_971
  | 18, _ => exact h_972
  | 19, _ => exact h_973
  | 20, _ => exact h_974
  | 21, _ => exact h_975
  | 22, _ => exact h_976
  | 23, _ => exact h_977
  | 24, _ => exact h_978
  | 25, _ => exact h_979
  | 26, _ => exact h_980
  | 27, _ => exact h_981
  | 28, _ => exact h_982
  | 29, _ => exact h_983
  | 30, _ => exact h_984
  | 31, _ => exact h_985
  | 32, _ => exact h_986
  | 33, _ => exact h_987
  | 34, _ => exact h_988
  | 35, _ => exact h_989
  | 36, _ => exact h_990
  | 37, _ => exact h_991
  | 38, _ => exact h_992
  | 39, _ => exact h_993
  | 40, _ => exact h_994
  | 41, _ => exact h_995
  | 42, _ => exact h_996
  | 43, _ => exact h_997
  | 44, _ => exact h_998
  | 45, _ => exact h_999
  | 46, _ => exact h_1000
  | 47, _ => exact h_1001
  | 48, _ => exact h_1002
  | 49, _ => exact h_1003
  | 50, _ => exact h_1004
  | 51, _ => exact h_1005
  | 52, _ => exact h_1006
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
