// Optional differential oracle for the private integrated conversion probe.
fn singular_check(name: &str, basis: &[Poly<5>], out: &[Poly<5>], dimension: usize) {
    use std::fmt::Write;
    let Some(dir) = std::env::var_os("ZEEBRA_SINGULAR_DIR") else {
        return;
    };
    let path = std::path::PathBuf::from(dir).join(format!("{name}.sing"));
    let mut script = String::from("ring R=65537,(x1,x2,x3,x4,x5),lp;\noption(redSB);\n");
    for (label, rows) in [("source", basis), ("candidate", out)] {
        write!(script, "ideal {label}=").unwrap();
        for (j, row) in rows.iter().enumerate() {
            if j > 0 {
                script.push_str(",\n");
            }
            script.push('0');
            for (m, c) in row.terms() {
                write!(script, "+({c})").unwrap();
                for (i, &e) in m.exponents().iter().enumerate() {
                    if e != 0 {
                        write!(script, "*x{}^{e}", i + 1).unwrap();
                    }
                }
            }
        }
        script.push_str(";\n");
    }
    // Match each distinct reference row exactly once up to a nonzero scalar.
    // Never reduce the candidate, which could hide extra or non-reduced rows.
    script.push_str(
        r#"
ideal reference=std(source);
int i,j,hits,matched;
for(i=1;i<=size(reference);i++){
    hits=0;
    for(j=1;j<=ncols(candidate);j++){
        if(candidate[j]!=0){
            if(reference[i]*leadcoef(candidate[j])==candidate[j]*leadcoef(reference[i])){
                hits++;
            }
        }
    }
    if(hits==1){matched++;}
}
if(matched==size(reference) && matched==ncols(candidate)){
    print("verified "+string(vdim(reference))+" "+string(matched));
}
quit;
"#,
    );
    std::fs::write(&path, script).unwrap();
    let result = std::process::Command::new("Singular")
        .arg("-q")
        .arg(path)
        .output()
        .expect("run Singular");
    let stdout = String::from_utf8_lossy(&result.stdout);
    let stderr = String::from_utf8_lossy(&result.stderr);
    let expected = format!("verified {dimension} {}", out.len());
    assert!(
        result.status.success() && stderr.is_empty() && stdout.trim() == expected,
        "{name}: expected {expected}, got {stdout} {stderr}"
    );
    eprintln!("{name} {expected}");
}
